"""Compare the preprint and the unpacked supplement with the published Zenodo edition."""

import argparse
import hashlib
import io
from http.client import HTTPException
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

SUPPLEMENT = Path(__file__).resolve().parents[1] / "supplement"
RECORD = "https://zenodo.org/api/records/25224671"
PAPER = "missing-items.pdf"
ARCHIVE = "missing-items-supplement.zip"
SHA256 = {
    PAPER: "b2fd87dd567951cbb52d50e1820d3257850b69cdf0c6c140a26292679eba2860",
    ARCHIVE: "fdf4398e8aa2d838a929bc5c6ab5dc5171bf26bebbbbdbad1f52ce15b5025bf7",
}


def read_asset(name, directory):
    if directory is not None:
        data = (directory / name).read_bytes()
    else:
        with urlopen(f"{RECORD}/files/{name}/content", timeout=90) as response:
            data = response.read()
            if len(data) != int(response.headers.get("Content-Length", len(data))):
                raise SystemExit(f"Incomplete download of {name}. Retry or use --from-dir.")
    digest = hashlib.sha256(data).hexdigest()
    if digest != SHA256[name]:
        raise SystemExit(f"SHA-256 mismatch for {name}: {digest}")
    print(f"{name}  SHA-256 OK")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-dir", type=Path, metavar="DIR",
                        help="read both original files from DIR instead of downloading them")
    args = parser.parse_args()
    read_asset(PAPER, args.from_dir)
    data = read_asset(ARCHIVE, args.from_dir)
    # The archive is pinned above. Compare file contents without extracting or writing.
    with ZipFile(io.BytesIO(data)) as archive:
        files = [item for item in archive.infolist() if not item.is_dir()]
        for item in files:
            local = SUPPLEMENT / item.filename
            if not local.is_file() or local.read_bytes() != archive.read(item):
                raise SystemExit(f"Missing or modified file: supplement/{item.filename}")
    print(f"All {len(files)} archived files match the checkout.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, HTTPException) as exc:
        raise SystemExit(f"Could not read release files: {exc}") from exc
