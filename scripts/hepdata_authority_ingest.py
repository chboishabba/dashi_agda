#!/usr/bin/env python3
"""Download and hash CMS HEPData resources without promoting a fit.

The runner discovers HEPData links from official CMS publication pages, fetches
record metadata and linked machine-readable assets, hashes every downloaded
byte, and emits an authority manifest. It does not invent missing records,
covariances, or theory predictions.
"""
from __future__ import annotations
import argparse, hashlib, json, re, urllib.request
from pathlib import Path
from urllib.parse import urljoin, urlparse

DEFAULT_SOURCES = {
    "SMP-20-003": "https://cms-results.web.cern.ch/cms-results/public-results/publications/SMP-20-003/index.html",
    "HIG-23-013": "https://cms-results.web.cern.ch/cms-results/public-results/publications/HIG-23-013/",
    "HIG-21-009": "https://www.hepdata.net/record/ins2659285"
}
ALLOWED = {"www.hepdata.net", "hepdata.net", "cms-results.web.cern.ch"}

def fetch(url: str) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": "dashi-hepdata-authority-ingest/1.0"})
    with urllib.request.urlopen(req, timeout=60) as response:
        return response.read()

def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def links_from_html(base: str, data: bytes) -> list[str]:
    text = data.decode("utf-8", errors="ignore")
    raw = re.findall(r'https?://[^"\\s<>]+|href=["\\']([^"\\']+)["\\']', text)
    links = []
    for item in raw:
        candidate = item if isinstance(item, str) else item[0]
        if not candidate:
            continue
        links.append(urljoin(base, candidate))
    return sorted(set(links))

def is_allowed(url: str) -> bool:
    return urlparse(url).hostname in ALLOWED

def is_asset(url: str) -> bool:
    low = url.lower().split("?", 1)[0]
    return low.endswith((".json", ".yaml", ".yml", ".csv", ".txt", ".zip", ".tar.gz"))

def record_links(page_url: str, page: bytes) -> list[str]:
    links = links_from_html(page_url, page)
    records = [u for u in links if "hepdata.net/record/" in u]
    direct = [u for u in links if is_asset(u) and is_allowed(u)]
    return sorted(set(records + direct))

def safe_name(url: str, index: int) -> str:
    parsed = urlparse(url)
    name = Path(parsed.path).name or f"resource-{index}"
    return f"{index:04d}-{name}"

def ingest(name: str, start_url: str, out: Path) -> dict:
    source_dir = out / name
    source_dir.mkdir(parents=True, exist_ok=True)
    page = fetch(start_url)
    page_path = source_dir / "source-page.html"
    page_path.write_bytes(page)
    candidates = record_links(start_url, page)
    # Known record URLs may expose JSON/YAML assets through their metadata page.
    if "hepdata.net/record/" in start_url:
        candidates.insert(0, start_url)
    records = []
    for i, url in enumerate(sorted(set(candidates))):
        if not is_allowed(url):
            continue
        try:
            body = fetch(url)
        except Exception as exc:
            records.append({"url": url, "downloaded": False, "error": str(exc)})
            continue
        path = source_dir / safe_name(url, i)
        path.write_bytes(body)
        records.append({"url": url, "path": str(path), "bytes": len(body),
                        "sha256": sha256(body), "downloaded": True})
    machine_assets = [x for x in records if x.get("downloaded") and is_asset(x["url"])]
    authority = bool(machine_assets) and any("hepdata.net/record/" in x["url"] for x in records)
    return {"name": name, "start_url": start_url, "authority_candidate": authority,
            "records": records, "raw_payload_required": True,
            "promotion": False}

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=Path("artifacts/hepdata"))
    ap.add_argument("--manifest", type=Path, default=Path("artifacts/hepdata/authority-manifest.json"))
    ap.add_argument("--source", action="append", metavar="NAME=URL")
    args = ap.parse_args()
    sources = dict(DEFAULT_SOURCES)
    for item in args.source or []:
        name, url = item.split("=", 1)
        sources[name] = url
    args.out_dir.mkdir(parents=True, exist_ok=True)
    result = {"schema": "DASHI-HEPData-Authority-Manifest-v1",
              "sources": [], "all_downloads_hashed": True,
              "authority_token": False, "promotion": False}
    for name, url in sources.items():
        try:
            result["sources"].append(ingest(name, url, args.out_dir))
        except Exception as exc:
            result["sources"].append({"name": name, "start_url": url,
                                      "authority_candidate": False, "error": str(exc)})
            result["all_downloads_hashed"] = False
    result["authority_token"] = (
        result["all_downloads_hashed"] and
        bool(result["sources"]) and
        all(s.get("authority_candidate", False) for s in result["sources"])
    )
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    args.manifest.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if result["authority_token"] else 2

if __name__ == "__main__":
    raise SystemExit(main())
