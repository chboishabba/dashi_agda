#!/usr/bin/env bash
# Local, opt-in Blaze probe. No installation, upload, CI, or private project scan.
# Upstream CLI contract: crates/blaze-cli-spec/src/blaze_app.rs
# blob e7a91a17fdcfa61944be0057142425dc341a4da1 (2026-12-01).
set -euo pipefail
if [[ $# != 1 ]]; then echo "usage: bash $0 NEW_OUTPUT_DIRECTORY" >&2; exit 2; fi
command -v blaze >/dev/null || { echo "Blaze not found on PATH" >&2; exit 2; }
out=$(realpath -m -- "$1")
mkdir -- "$out"
mkdir -- "$out/fixture" "$out/fixture/src" "$out/logs"
cat > "$out/fixture/Cargo.toml" <<'EOF'
[package]
name = "hf_blaze_probe"
version = "0.1.0"
edition = "2021"
[dependencies]
EOF
cat > "$out/fixture/src/main.rs" <<'EOF'
#[inline(never)]
fn shared(a: u8, b: u8, c: u8) -> u8 {
    let x = a.wrapping_add(b);
    x.wrapping_add(x).wrapping_add(c)
}
#[inline(never)]
fn branch(a: u8, b: u8) -> u8 {
    if a == 0 { b } else { a.wrapping_add(b) }
}
#[inline(never)]
fn loop_sum(mut a: u8, mut b: u8) -> u8 {
    while a != 0 { a = a.wrapping_sub(1); b = b.wrapping_add(1); }
    b
}
#[inline(never)]
fn memory(a: u8, b: u8) -> u8 {
    let mut cells = [a, b]; cells[0] = branch(cells[0], cells[1]); cells[0]
}
fn main() {
    for (a,b) in [(0u8,0u8),(0,255),(1,255),(127,128),(250,98),(255,255)] {
        println!("{a},{b}:{}:{}:{}:{}",shared(a,b,10),branch(a,b),loop_sum(a,b),memory(a,b));
    }
}
EOF
cd "$out/fixture"
printf 'probe\tstatus\n' > "$out/status.tsv"
probe() {
    local label=$1 rc=0; shift
    printf '[%s] %s\n' "$label" "$*" >&2
    timeout --kill-after=5s 90s "$@" >"$out/logs/$label.stdout" 2>"$out/logs/$label.stderr" || rc=$?
    printf '%s\t%s\n' "$label" "$rc" >>"$out/status.tsv"
    printf '[%s] exit=%s\n' "$label" "$rc" >&2
}
probe version blaze version
probe toolchain blaze toolchain
probe inspect-help blaze help inspect
probe run-help blaze help run
probe build-help blaze help build
probe check blaze check
for item in shared branch loop_sum memory; do
    probe "inspect-$item" blaze inspect "src/main.rs::$item"
done
probe run blaze run
# Optional independent installed Rust compiler reference, no network fetch.
if command -v rustc >/dev/null; then
    probe rustc-version rustc --version
    probe rustc-build rustc --edition=2021 src/main.rs -o "$out/ref"
    if [[ -x "$out/ref" ]]; then
        probe rustc-run "$out/ref"
        # Some Blaze versions print extra status to stdout: preserve raw logs.
        grep -E '^[0-9]+,[0-9]+:[0-9]+:[0-9]+:[0-9]+:[0-9]+$' "$out/logs/run.stdout" > "$out/blaze-values.txt" || true
        if [[ $(wc -l < "$out/blaze-values.txt") -eq 6 ]] &&
           grep -qx 
            echo 'reference_match=1' > "$out/comparison.txt"
        else
            echo 'reference_match=0_or_missing' > "$out/comparison.txt"
        fi
        probe rustc-mir rustc --edition=2021 --emit=mir src/main.rs -o "$out/rustc-reference.mir"
    fi
fi
# Optional compiled/JIT artifact, no broad cache collection.
probe build blaze build --output "$out/blaze-probe"
if [[ -x "$out/blaze-probe" ]]; then
    probe built-run "$out/blaze-probe"
    if command -v objdump >/dev/null; then
        probe symbols objdump -t "$out/blaze-probe"
    fi
fi
printf 'machine=%s\n' "$(uname -m)" > "$out/platform.txt"
# Hash only curated probe files, not the host cache or environment.
(cd "$out"; sha256sum fixture/Cargo.toml fixture/src/main.rs status.tsv platform.txt logs/* > SHA256SUMS)
printf 'Capture directory: %s\nReview logs for local paths before sharing. No data uploaded.\n' "$out"
run\t0' "$out/status.tsv" &&
           grep -qx 
            echo 'reference_match=1' > "$out/comparison.txt"
        else
            echo 'reference_match=0_or_missing' > "$out/comparison.txt"
        fi
        probe rustc-mir rustc --edition=2021 --emit=mir src/main.rs -o "$out/rustc-reference.mir"
    fi
fi
# Optional compiled/JIT artifact, no broad cache collection.
probe build blaze build --output "$out/blaze-probe"
if [[ -x "$out/blaze-probe" ]]; then
    probe built-run "$out/blaze-probe"
    if command -v objdump >/dev/null; then
        probe symbols objdump -t "$out/blaze-probe"
    fi
fi
printf 'machine=%s\n' "$(uname -m)" > "$out/platform.txt"
# Hash only curated probe files, not the host cache or environment.
(cd "$out"; sha256sum fixture/Cargo.toml fixture/src/main.rs status.tsv platform.txt logs/* > SHA256SUMS)
printf 'Capture directory: %s\nReview logs for local paths before sharing. No data uploaded.\n' "$out"
rustc-run\t0' "$out/status.tsv" &&
           cmp -s "$out/blaze-values.txt" "$out/logs/rustc-run.stdout"; then
            echo 'reference_match=1' > "$out/comparison.txt"
        else
            echo 'reference_match=0_or_missing' > "$out/comparison.txt"
        fi
        probe rustc-mir rustc --edition=2021 --emit=mir src/main.rs -o "$out/rustc-reference.mir"
    fi
fi
# Optional compiled/JIT artifact, no broad cache collection.
probe build blaze build --output "$out/blaze-probe"
if [[ -x "$out/blaze-probe" ]]; then
    probe built-run "$out/blaze-probe"
    if command -v objdump >/dev/null; then
        probe symbols objdump -t "$out/blaze-probe"
    fi
fi
printf 'machine=%s\n' "$(uname -m)" > "$out/platform.txt"
# Hash only curated probe files, not the host cache or environment.
(cd "$out"; sha256sum fixture/Cargo.toml fixture/src/main.rs status.tsv platform.txt logs/* > SHA256SUMS)
printf 'Capture directory: %s\nReview logs for local paths before sharing. No data uploaded.\n' "$out"
