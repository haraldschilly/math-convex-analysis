"""Draw `preview.png`, the picture that a link to the site shows: a convex function, its epigraph and
a supporting line. Only the standard library; the same file on every build.
"""

import struct
import zlib
from pathlib import Path

WIDTH, HEIGHT = 1200, 630
BACKGROUND, EPIGRAPH = (22, 50, 74), (38, 76, 108)
CURVE, LINE, AXIS = (244, 246, 248), (127, 182, 224), (90, 122, 148)


def curve(x: float) -> float:
    """The row of the graph at the column `x` (rows count downwards)."""
    return 500 - ((x - 520) / 27) ** 2


def mix(a: tuple, b: tuple, t: float) -> tuple:
    return tuple(round(p + (q - p) * t) for p, q in zip(a, b))


def draw(path: Path) -> None:
    touch = 760
    slope = -2 * (touch - 520) / 27 ** 2
    columns = []
    for x in range(WIDTH):
        steep = -2 * (x - 520) / 27 ** 2
        # half widths of the curve and of the line, measured vertically
        columns.append((curve(x), 4 * (1 + steep * steep) ** 0.5, curve(touch) + slope * (x - touch),
                        2.5 * (1 + slope * slope) ** 0.5))
    rows = bytearray()
    for y in range(HEIGHT):
        rows.append(0)  # no filter
        for x in range(WIDTH):
            graph, wide, tangent, narrow = columns[x]
            color = EPIGRAPH if y < graph and 80 < x < 1120 else BACKGROUND
            if abs(y - 540) < 1.5 or abs(x - 110) < 1.5:
                color = AXIS
            if 80 < x < 1120:
                if (near := narrow + 0.5 - abs(y - tangent)) > 0:
                    color = mix(color, LINE, min(near, 1))
                if (near := wide + 0.5 - abs(y - graph)) > 0:
                    color = mix(color, CURVE, min(near, 1))
            dot = 12.5 - ((x - touch) ** 2 + (y - curve(touch)) ** 2) ** 0.5
            if dot > 0:
                color = mix(color, LINE, min(dot, 1))
            rows.extend(color)

    def chunk(kind: bytes, data: bytes) -> bytes:
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))

    header = struct.pack(">IIBBBBB", WIDTH, HEIGHT, 8, 2, 0, 0, 0)
    path.write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"IDAT", zlib.compress(bytes(rows), 9))
                     + chunk(b"IEND", b""))
