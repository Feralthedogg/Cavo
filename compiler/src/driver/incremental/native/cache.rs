//! Native action metadata and certified package interface storage.
use super::entry;
use crate::{
    codegen::partitions,
    driver::incremental::{
        codec::{MAX_FILE, Record},
        frontend::write_owned,
        generics, read,
        receipt::Action,
    },
    external::Digest,
    modular::capsule::NativeView,
    mono::native::Request,
    native::{PackageObject, PackageSession},
    stdlib::interface::Library,
};
use std::{collections::BTreeSet, path::PathBuf};

const SHARED_RECLAIM: u8 = 1 << 3;

pub(super) struct PackageUnit {
    pub(super) view: NativeView,
    pub(super) objects: PackageObjects,
    pub(super) instances: BTreeSet<Request>,
    pub(super) source_check_clean: bool,
}

pub(super) struct PackageCache {
    pub(super) interface: PathBuf,
    pub(super) action: PathBuf,
    pub(super) input: Digest,
    pub(super) source_key: Option<Digest>,
    pub(super) key: Digest,
}

pub(super) struct PackageObjects {
    pub(super) standard_imports: u8,
    pub(super) shared_reclaim: bool,
    pub(super) entry_callees: entry::Catalog,
    pub(super) helpers: BTreeSet<u16>,
    pub(super) core: PackageObject,
    pub(super) bodies: Vec<(u8, PackageObject)>,
}

impl PackageObjects {
    fn load(
        session: &PackageSession<'_>,
        namespace: &str,
        action: &Action,
    ) -> Option<(Self, BTreeSet<Request>)> {
        let (&flags, data) = action.data.split_first()?;
        let standard_imports = flags & Library::ALL_FLAGS;
        let shared_reclaim = flags & SHARED_RECLAIM != 0;
        if flags & !(Library::ALL_FLAGS | SHARED_RECLAIM) != 0 {
            return None;
        }
        let (&count, data) = data.split_first()?;
        if usize::from(count) > partitions::package::SLOTS {
            return None;
        }
        let mut remaining = data;
        let mut bodies = Vec::new();
        let mut slots = BTreeSet::new();
        for _ in 0..count {
            let (entry, rest) = remaining.split_at_checked(33)?;
            remaining = rest;
            let slot = entry[0];
            if usize::from(slot) >= partitions::package::SLOTS || !slots.insert(slot) {
                return None;
            }
            let name = partitions::package::name(namespace, slot.into());
            bodies.push((
                slot,
                session.object(&name, Digest(entry[1..].try_into().ok()?))?,
            ));
        }
        let (count, data) = remaining.split_at_checked(2)?;
        let count = u16::from_le_bytes(count.try_into().ok()?) as usize;
        let (indices, remaining) = data.split_at_checked(2 * count)?;
        let helpers = indices
            .as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(u16::from_le_bytes)
            .collect();
        let (entry_callees, remaining) = entry::Catalog::decode(remaining)?;
        let core = session.object(namespace, action.object)?;
        Some((
            Self {
                standard_imports,
                shared_reclaim,
                entry_callees,
                helpers,
                core,
                bodies,
            },
            generics::decode(remaining)?,
        ))
    }

    fn action(&self, instances: &BTreeSet<Request>) -> Option<Action> {
        let encoded = generics::encode(instances)?;
        let mut data = Vec::with_capacity(2 + 33 * self.bodies.len() + encoded.len());
        let reclaim = if self.shared_reclaim {
            SHARED_RECLAIM
        } else {
            0
        };
        data.push(self.standard_imports | reclaim);
        data.push(u8::try_from(self.bodies.len()).ok()?);
        for (slot, body) in &self.bodies {
            data.push(*slot);
            data.extend_from_slice(&body.key().0);
        }
        data.extend_from_slice(&u16::try_from(self.helpers.len()).ok()?.to_le_bytes());
        for index in &self.helpers {
            data.extend_from_slice(&index.to_le_bytes());
        }
        self.entry_callees.encode(&mut data);
        data.extend_from_slice(&encoded);
        Some(Action {
            object: self.core.key(),
            data,
        })
    }

    pub(super) fn trace(&self, namespace: &str) {
        self.core.trace(namespace);
        for (slot, body) in &self.bodies {
            body.trace(&partitions::package::name(namespace, (*slot).into()));
        }
    }
}

impl PackageCache {
    pub(super) fn load(
        &self,
        session: &PackageSession<'_>,
        namespace: &str,
    ) -> Result<Option<PackageUnit>, String> {
        let interface = read(&self.interface, MAX_FILE)
            .and_then(|bytes| Record::read(bytes, self.input))
            .and_then(|record| Some((record.decode(namespace)?, record.source_check_clean())));
        if let Some((interface, source_check_clean)) = interface
            && let Some(record) = Action::read(&self.action, self.key)
            && let Some((objects, instances)) = PackageObjects::load(session, namespace, &record)
        {
            return Ok(Some(PackageUnit {
                view: NativeView::new(interface)?,
                objects,
                instances,
                source_check_clean,
            }));
        }
        Ok(None)
    }

    pub(super) fn write(&self, unit: &PackageUnit) {
        if let Some(bytes) = Record::write_with_source(
            self.input,
            &unit.view.interface,
            self.source_key,
            unit.source_check_clean,
        ) {
            write_owned(&self.interface, &bytes, b"CAVI\x01");
            if let Some(action) = unit.objects.action(&unit.instances) {
                action.write(&self.action, self.key);
            }
        }
    }
}
