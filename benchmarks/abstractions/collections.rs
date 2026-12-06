fn step(state: u64, word: u64) -> u64 {
    state.rotate_left(11) ^ word
}

fn word_after(word: u64) -> u64 {
    let first = word ^ (word << 13);
    let second = first ^ (first >> 7);
    second ^ (second << 17)
}

fn index_fold(values: &[u64], mut state: u64) -> u64 {
    let mut index = 0;
    while index < values.len() {
        state = step(state, values[index]);
        index += 1;
    }
    state
}

fn slice_fold(values: &[u64], mut state: u64) -> u64 {
    for &word in values {
        state = step(state, word);
    }
    state
}

fn borrowed_vec_fold(values: &Vec<u64>, mut state: u64) -> u64 {
    for &word in values {
        state = step(state, word);
    }
    state
}

fn owned_vec_fold(values: Vec<u64>, mut state: u64) -> u64 {
    for word in values {
        state = step(state, word);
    }
    state
}

fn owned_index_fold(values: Vec<u64>, state: u64) -> u64 {
    index_fold(values.as_slice(), state)
}

fn borrowed_repetitions(mode: usize, values: &Vec<u64>, mut state: u64) -> u64 {
    for _ in 0..64 {
        state = match mode {
            1 => index_fold(values.as_slice(), state),
            2 => slice_fold(values.as_slice(), state),
            _ => borrowed_vec_fold(values, state),
        };
    }
    state
}

fn input(length: usize, mut seed: u64) -> Vec<u64> {
    let mut items = Vec::with_capacity(length);
    for _ in 0..length {
        seed = word_after(seed);
        items.push(seed);
    }
    items
}

fn main() {
    let mode = std::env::args_os().count();
    let length = if mode <= 3 { 262_139 } else { 2_097_143 };
    let values = input(length, 0x6a09_e667_f3bc_c909);
    let seed = 0x243f_6a88_85a3_08d3;
    let begin = std::time::Instant::now();
    let result = match mode {
        1..=3 => borrowed_repetitions(mode, &values, seed),
        4 => owned_index_fold(values, seed),
        _ => owned_vec_fold(values, seed),
    };
    println!("{result} {}", begin.elapsed().as_nanos());
}
