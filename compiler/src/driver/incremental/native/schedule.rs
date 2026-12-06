//! Resolved packages are in dependency-first order. Work can complete out of
//! order within a level, while result slots retain the original link order.
use crate::build_cache::collect_worker_results;
use std::thread;

pub(in crate::driver::incremental) fn run<T: Send + Sync, E: Send>(
    dependencies: &[Vec<usize>],
    workers: usize,
    build: impl Fn(usize, &[Option<T>]) -> Result<T, E> + Sync,
) -> Result<Vec<T>, E> {
    run_prioritized(dependencies, workers, build, |_| false)
}

pub(super) fn run_prioritized<T: Send + Sync, E: Send>(
    dependencies: &[Vec<usize>],
    workers: usize,
    build: impl Fn(usize, &[Option<T>]) -> Result<T, E> + Sync,
    terminal: impl Fn(&E) -> bool,
) -> Result<Vec<T>, E> {
    assert!(workers > 0);
    let mut ready: Vec<Option<T>> = dependencies.iter().map(|_| None).collect();
    for level in levels(dependencies) {
        for batch in level.chunks(workers) {
            let results = if let [index] = *batch {
                vec![build(index, &ready)?]
            } else {
                thread::scope(|scope| {
                    let ready = &ready;
                    let build = &build;
                    let pending: Vec<_> = batch
                        .iter()
                        .map(|&index| scope.spawn(move || build(index, ready)))
                        .collect();
                    collect_worker_results(
                        pending
                            .into_iter()
                            .map(|job| job.join().expect("native package compiler panicked")),
                        &terminal,
                    )
                })?
            };
            for (&index, unit) in batch.iter().zip(results) {
                ready[index] = Some(unit);
            }
        }
    }
    Ok(ready
        .into_iter()
        .map(|unit| unit.expect("built package"))
        .collect())
}

fn levels(dependencies: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut depths = Vec::with_capacity(dependencies.len());
    let mut levels: Vec<Vec<usize>> = Vec::new();
    for (index, parents) in dependencies.iter().enumerate() {
        let depth = parents.iter().map(|&id| depths[id] + 1).max().unwrap_or(0);
        depths.push(depth);
        if depth == levels.len() {
            levels.push(Vec::new());
        }
        levels[depth].push(index);
    }
    levels
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        sync::{
            Condvar, Mutex,
            atomic::{AtomicBool, Ordering},
        },
        time::Duration,
    };

    #[test]
    fn siblings_overlap_and_results_keep_graph_order() {
        // Package 2 is independent of 0 and 1 despite coming after 1 in
        // the resolver's graph order.
        let graph = [vec![], vec![0], vec![], vec![1, 2]];
        let started = (Mutex::new(0), Condvar::new());
        let values = run(&graph, 2, |id, ready| {
            for &parent in &graph[id] {
                assert_eq!(ready[parent], Some(parent));
            }
            if graph[id].is_empty() {
                let (count, signal) = &started;
                let mut count = count.lock().unwrap();
                *count += 1;
                signal.notify_all();
                let (count, _) = signal
                    .wait_timeout_while(count, Duration::from_secs(5), |n| *n < 2)
                    .unwrap();
                assert_eq!(*count, 2, "independent packages must overlap");
            }
            Ok::<_, ()>(id)
        })
        .unwrap();
        assert_eq!(values, [0, 1, 2, 3]);
    }

    #[test]
    fn failed_batch_joins_workers_and_does_not_start_its_consumer() {
        let finished = AtomicBool::new(false);
        let result = run(&[vec![], vec![], vec![0, 1]], 2, |id, _ready| match id {
            0 => Err("broken package"),
            1 => {
                finished.store(true, Ordering::Relaxed);
                Ok(())
            }
            _ => panic!("a failed dependency must prevent its consumer from starting"),
        });
        assert_eq!(result, Err("broken package"));
        assert!(finished.load(Ordering::Relaxed));
    }

    #[test]
    fn terminal_worker_failure_takes_precedence_over_a_retry() {
        let results = run_prioritized(
            &[vec![], vec![]],
            2,
            |id, _| Err::<(), _>(["wider build required", "LLVM tool failed"][id]),
            |error| *error == "LLVM tool failed",
        );
        assert_eq!(results, Err("LLVM tool failed"));
    }
}
