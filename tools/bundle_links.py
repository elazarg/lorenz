"""Pin links to omitted source files in the archive's copies of the guides."""
from pathlib import Path
import re
import sys
from urllib.parse import quote, unquote, urlsplit


# The guides use inline Markdown links. Leave code spans and fenced examples alone.
INLINE = re.compile(r"(`+).*?\1|(?<=\]\()([^()\s<>]+)(?=\))")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
REPO = "https://github.com/elazarg/lorenz"


def rewrite(text, destination):
    fence = None
    for line in text.splitlines(keepends=True):
        marker = FENCE.match(line)
        if fence:
            if marker and marker[1].startswith(fence) and not marker[2].strip():
                fence = None
        elif marker:
            fence = marker[1]
        else:
            line = INLINE.sub(lambda m: destination(m[2]) if m[2] else m[0], line)
        yield line


def bundle_links(bundle):
    commit = (bundle / "COMMIT").read_text().strip()
    root = Path.cwd()
    for page in sorted(bundle.rglob("*.md")):
        doc = page.relative_to(bundle)

        def destination(raw):
            url = urlsplit(raw)
            if url.scheme or url.netloc or not url.path or url.path.startswith("/"):
                return raw
            path = (doc.parent / unquote(url.path)).resolve().relative_to(root)
            if (bundle / path).exists():
                return raw
            if not path.exists():
                raise SystemExit(f"{doc} links to a missing source file {raw}")
            kind = "tree" if path.is_dir() else "blob"
            return f"{REPO}/{kind}/{commit}/{quote(path.as_posix())}{raw[len(url.path):]}"

        original = page.read_bytes().decode()
        updated = "".join(rewrite(original, destination))
        if updated != original:
            page.write_bytes(updated.encode())


if __name__ == "__main__":
    bundle_links(Path(sys.argv[1]))
