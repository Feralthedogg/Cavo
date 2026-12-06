const SEED: u64 = 0x6a09_e667_f3bc_c909;

#[cfg(wide_word)]
mod kernels {
    use super::SEED;

    fn rotate(value: u64) -> u64 {
        (value << 13) | (value >> 51)
    }

    fn wrapped(value: u64, word: u64) -> u64 {
        let pair = (u128::from(word) << 64) | u128::from(value);
        let low = (pair ^ (u128::from(word) << 7)) & u128::from(u64::MAX);
        rotate(u64::try_from(low).unwrap())
    }

    fn direct(value: u64, word: u64) -> u64 {
        rotate(value ^ (word << 7))
    }

    pub fn run(mode: usize) -> u64 {
        let mut state = SEED ^ (mode as u64 & 1);
        if mode > 2 {
            let mut word = 0;
            while word < 8_000_000 {
                state = wrapped(state, word);
                word += 1;
            }
        } else {
            let mut word = 0;
            while word < 8_000_000 {
                state = direct(state, word);
                word += 1;
            }
        }
        state
    }
}

#[cfg(not(wide_word))]
mod kernels {
    use super::SEED;

    const COUNT: u64 = 80_000_003;

    fn mix(state: u64, word: u64, salt: u64) -> u64 {
        (state ^ ((word << 7) | salt)).rotate_left(13)
    }

    trait Mix {
        fn step(&self, state: u64, word: u64) -> u64;
    }

    struct Mixer {
        salt: u64,
    }

    impl Mix for Mixer {
        fn step(&self, state: u64, word: u64) -> u64 {
            mix(state, word, self.salt)
        }
    }

    fn direct(count: u64, seed: u64) -> u64 {
        let mut state = seed;
        let mut word = 0;
        while word < count {
            state = mix(state, word, seed);
            word += 1;
        }
        state
    }

    fn with_generic<T: Mix>(count: u64, seed: u64, op: T) -> u64 {
        let mut state = seed;
        let mut word = 0;
        while word < count {
            state = op.step(state, word);
            word += 1;
        }
        state
    }

    fn with_iterator(count: u64, seed: u64) -> u64 {
        let mut state = seed;
        for word in 0..count {
            state = mix(state, word, seed);
        }
        state
    }

    fn with_closure<F: Fn(u64, u64) -> u64>(count: u64, seed: u64, op: F) -> u64 {
        let mut state = seed;
        let mut word = 0;
        while word < count {
            state = op(state, word);
            word += 1;
        }
        state
    }

    pub fn run(mode: usize) -> u64 {
        let salt = SEED;
        match mode {
            1 => direct(COUNT, salt),
            2 => with_generic(COUNT, salt, Mixer { salt }),
            3 => with_iterator(COUNT, salt),
            _ => with_closure(COUNT, salt, move |state, word| mix(state, word, salt)),
        }
    }
}

fn main() {
    println!("{}", kernels::run(std::env::args_os().count()));
}
