// cmpmod <exact_file> <mod_file> <p>: check exact coefficients reduce to the modular ones on the common range
fn read(f: &str) -> Vec<u128> { std::fs::read_to_string(f).unwrap().lines().filter(|l| !l.trim().is_empty()).map(|l| l.split_whitespace().nth(1).unwrap().parse().unwrap()).collect() }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let e = read(&a[1]); let m = read(&a[2]); let p: u128 = a[3].parse().unwrap();
    let n = e.len().min(m.len());
    let bad = (0..n).filter(|&i| e[i] % p != m[i]).count();
    println!("compared {} coefficients, mismatches {}", n, bad);
}
