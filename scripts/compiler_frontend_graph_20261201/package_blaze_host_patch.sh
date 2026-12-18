#!/usr/bin/env bash
# Extract tracked host compatibility changes from a known disposable worktree.
# Never mutate that worktree. The exact known exporter hook is excluded.
# Review the output before use or commit; no automatic uploads.
set -euo pipefail
[[ $# == 2 ]] || { echo "usage: bash $0 PATCHED_BLAZE_WORKTREE NEW_PATCH_DIRECTORY" >&2; exit 2; }
here=$(cd -- "$(dirname -- "$0")" && pwd)
src=$(realpath -- "$1"); out=$(realpath -m -- "$2")
rev=6ccd12aa99b0c70890c699aa4feb8dc712295ff3
rel=crates/blaze-ladder/src/front2/tables/task.rs
[[ $(git -C "$src" rev-parse HEAD) == "$rev" ]] || { echo "wrong upstream revision" >&2; exit 2; }
case "$out/" in "$src/"*) echo "patch output must be outside worktree" >&2; exit 2;; esac
# Do not silently drop an actual compatibility edit in the oracle file.
node - "$here" "$src/$rel" <<'NODE'
const fs=require("node:fs"),path=require("node:path");
const [here,file]=process.argv.slice(2);
const C=require(path.join(here,"blaze_kept_capture"));
const text=fs.readFileSync(file,"utf8");
if(C.blob(text)!==C.pin){
 const hooks=["blaze_kept_export.rs.inc","blaze_kept_export_control.rs.inc","blaze_kept_export_runtime.rs.inc"];
 const exact=hooks.some(n=>{const hook=fs.readFileSync(path.join(here,n),"utf8");return text.includes(hook)&&C.blob(text.replace(hook,""))===C.pin});
 if(!exact)throw Error("oracle differs beyond a known hook; review and package separately");
}
NODE
mkdir -- "$out"
git -C "$src" diff --no-ext-diff --no-textconv --binary --full-index --no-color --no-renames --src-prefix=a/ --dst-prefix=b/ HEAD -- . ":(exclude)$rel" > "$out/host.patch"
# Untracked files are not collected. Preserve a count only; no unrelated contents.
git -C "$src" ls-files --others --exclude-standard -z | tr -cd '\000' | wc -c > "$out/untracked-count"
printf '%s\n' "$rev" > "$out/upstream-revision"
(cd "$out"; sha256sum host.patch upstream-revision > SHA256SUMS)
echo "Review $out/host.patch before use. Untracked files are not included."
