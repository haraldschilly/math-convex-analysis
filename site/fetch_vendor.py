#!/usr/bin/env python3
"""Download the files that the API documentation loads from other servers, so that the website serves them itself:
MathJax (Apache-2.0), the Lato fonts (SIL Open Font License, the package also MIT) and the JuliaMono fonts (SIL Open
Font License), each at a fixed version and with a checked SHA-256, with their licenses.

    python3 site/fetch_vendor.py [DIR]

`DIR` is `.lake/site-vendor` by default, where `site/api_docs.py` looks for it (or `SITE_VENDOR`).
"""

import hashlib
import io
import os
import shutil
import sys
import tarfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NPM = "https://registry.npmjs.org"
# the packages: (folder, address, SHA-256, the members to take: name in the archive, or a folder ending in `/`)
PACKAGES = [
    ("mathjax", f"{NPM}/mathjax/-/mathjax-3.2.2.tgz", "1b9c0a1c44df864e915690558e72adb9cc5203360daefd385084ced3b6c64c09",
     ("package/es5/", "package/LICENSE")),
    ("lato", f"{NPM}/lato-font/-/lato-font-3.0.0.tgz", "24872412f6ff9d643a53f61b31d443f981f54bd018c4f0235b6502ecda724a41",
     ("package/css/", "package/fonts/")),
]
JULIAMONO = "https://cdnjs.cloudflare.com/ajax/libs/juliamono/0.051/"
JULIAMONO_FILES = {
    "juliamono.css": "1cdc8e8c22e6b29265e8d0d409297cea50cee88b7d44470ac9ec88cf6f3359f2",
    "JuliaMono-Black.woff2": "cdcc06c209fb40631c3cca9bc7469a373cd19e84362e3001a1f7a9a2ade6e426",
    "JuliaMono-BlackItalic.woff2": "4f2c4ae39a66f90868d49988395588bfdf88e5382e2f0200696d4f272f5ef365",
    "JuliaMono-Bold.woff2": "1581d08562f264237b940a380d83680db4a1af842dc2a7bf24f20babcf34c409",
    "JuliaMono-BoldItalic.woff2": "034bc6762399746b3469a1a3d89459efbe84073c633b31b05705c2b54c870029",
    "JuliaMono-ExtraBold.woff2": "4601ece871f487591544ed50e2765927d34934a267d853800f49ed4a3860d094",
    "JuliaMono-ExtraBoldItalic.woff2": "04fe81c40eb75f3191604f457082091056b4f2c036202fbbbabebf8e18556d5b",
    "JuliaMono-Light.woff2": "f5f2bada85ad7b3f9e332dc29c20470ffdb425a7be21730cd4ea038e5396dbfa",
    "JuliaMono-LightItalic.woff2": "ff9ecbdc50cddb7eb5769c87d96ba3731c705bb6b898206afe8a0a2f2522600a",
    "JuliaMono-Medium.woff2": "621987ae9911893bf725399c788dbdaf58d8d97337fd1bf3e651798c53beedce",
    "JuliaMono-MediumItalic.woff2": "d6555e181795ea22ffe262ba245f29a12498016aa6abafba74de1037ac80f281",
    "JuliaMono-Regular.woff2": "43f5dfca02a03035f89799da5af150f28d5c4aff729753076094c687fc61b063",
    "JuliaMono-RegularItalic.woff2": "d99ccedca7c8ff3710afa34c3cb1e5ffcce1cffa37fd68e686cb93e86d527d33",
    "JuliaMono-SemiBold.woff2": "d5e46a969c60555d36a353f0db391776e092e944b050ae3859aff89169793611",
    "JuliaMono-SemiBoldItalic.woff2": "2810087361ee37e5d270353f36a8eacc1b8f730dc2dd5df00307723584ef44a7",
}
# license texts that are not part of the downloads above: (path, address, SHA-256)
LICENSES = [
    ("juliamono/LICENSE", "https://raw.githubusercontent.com/cormullion/juliamono/v0.051/LICENSE",
     "bae3beff9e15f1a680c2764c4bbdb25b995b9bf539aeaf8467482a495c75ad0c"),
    ("lato/LICENSE",
     "https://raw.githubusercontent.com/google/fonts/d50d12f162efc7bde4ce60f64b03949c56c9f317/ofl/lato/OFL.txt",
     "74ba064d03f1f1c4a952da936c3eb71866c34404916734de3cae73b34357e59e"),
]


def directory() -> Path:
    return Path(os.environ.get("SITE_VENDOR") or ROOT / ".lake" / "site-vendor")


def fetch(address: str, sha256: str) -> bytes:
    request = urllib.request.Request(address, headers={"User-Agent": "site-build"})
    with urllib.request.urlopen(request, timeout=300) as response:
        data = response.read()
    found = hashlib.sha256(data).hexdigest()
    if found != sha256:
        raise SystemExit(f"{address}: SHA-256 is {found}, expected {sha256}")
    return data


def save(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def main() -> None:
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else directory()
    shutil.rmtree(out, ignore_errors=True)
    for folder, address, sha256, take in PACKAGES:
        with tarfile.open(fileobj=io.BytesIO(fetch(address, sha256)), mode="r:gz") as archive:
            for member in archive.getmembers():
                name = member.name
                if member.isfile() and ".." not in name and any(
                        name == t or t.endswith("/") and name.startswith(t) for t in take):
                    save(out / folder / name.removeprefix("package/"), archive.extractfile(member).read())
    for name, sha256 in JULIAMONO_FILES.items():
        save(out / "juliamono" / name, fetch(JULIAMONO + name, sha256))
    for path, address, sha256 in LICENSES:
        save(out / path, fetch(address, sha256))
    print(f"OK: {sum(f.is_file() for f in out.rglob('*'))} files in {out}")


if __name__ == "__main__":
    main()
