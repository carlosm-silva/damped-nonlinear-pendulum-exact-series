"""Export curated static keyframes from rendered manim-slides videos into a PDF handout."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import av
from PIL import Image

KeyframeSpec = tuple[str, int, str | float]

# Select settled initial/intermediate/final keyframes so the static PDF skips
# incremental click builds while preserving every diagram that is morphed or replaced.
CURATED_KEYFRAMES: list[KeyframeSpec] = [
    ("TitleSlide", 1, "last"),
    ("SlideA1", 4, "last"),
    ("SlideB1", 3, 0.20),
    ("SlideB1", 7, "last"),
    ("SlideB2", 2, "last"),
    ("SlideB3", 3, "last"),
    ("SlideB4", 4, "last"),
    ("SlideB5", 5, "last"),
    ("SlideB6", 5, "last"),
    ("SlideC1", 3, "last"),
    ("SlideC1", 4, "last"),
    ("SlideC1", 5, "last"),
    ("SlideC2", 3, "last"),
    ("SlideC2", 4, "last"),
    ("SlideC2", 6, "last"),
    ("SlideD1", 3, "last"),
]


def extract_keyframe(
    slides_dir: Path,
    scene: str,
    segment_index: int,
    position: str | float,
) -> Image.Image:
    """Decode one frame from a rendered manim-slides segment MP4."""
    manifest_path = slides_dir / f"{scene}.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(
            f"Missing rendered slide manifest: {manifest_path}. Run `make render` first."
        )

    slides = json.loads(manifest_path.read_text(encoding="utf-8"))["slides"]
    if segment_index >= len(slides):
        raise IndexError(
            f"{scene} has {len(slides)} segments; requested segment {segment_index}."
        )

    video_path = Path(slides[segment_index]["file"])
    if not video_path.is_file():
        video_path = slides_dir.parent / video_path
    if not video_path.is_file():
        raise FileNotFoundError(f"Missing segment video: {video_path}")

    with av.open(str(video_path)) as container:
        frames = [frame.to_image().convert("RGB") for frame in container.decode(video=0)]

    if not frames:
        raise RuntimeError(f"No video frames decoded from {video_path}")

    if position == "last":
        return frames[-1]
    if position == "first":
        return frames[0]
    if isinstance(position, (int, float)):
        idx = max(0, min(len(frames) - 1, int(round(position * (len(frames) - 1)))))
        return frames[idx]
    raise ValueError(f"Unsupported frame position specifier: {position!r}")


def build_pdf(
    slides_dir: Path,
    output_pdf: Path,
    resolution: float = 192.0,
) -> int:
    """Assemble all curated keyframes into a widescreen PDF document."""
    images = [
        extract_keyframe(slides_dir, scene, seg_idx, pos)
        for scene, seg_idx, pos in CURATED_KEYFRAMES
    ]
    output_pdf.parent.mkdir(parents=True, exist_ok=True)
    images[0].save(
        output_pdf,
        "PDF",
        resolution=resolution,
        save_all=True,
        append_images=images[1:],
        title=(
            "Using LLM Agents to Solve a '300-Year-Old Open Problem': "
            "An Agentic Workflow Study on the Damped Nonlinear Pendulum"
        ),
        author="Carlos Silva",
        subject="PHYS 530 Theoretical Mechanics Presentation",
    )
    return len(images)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--slides-dir",
        type=Path,
        default=Path("slides"),
        help="Path to rendered manim-slides JSON/MP4 folder (default: slides)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("presentation.pdf"),
        help="Output PDF path (default: presentation.pdf)",
    )
    parser.add_argument(
        "--resolution",
        type=float,
        default=192.0,
        help="PDF DPI used by Pillow; 192 DPI maps 2560x1440 to 13.33x7.5 in",
    )
    args = parser.parse_args()
    pages = build_pdf(args.slides_dir, args.output, resolution=args.resolution)
    size_mb = args.output.stat().st_size / (1024 * 1024)
    print(f"Wrote {pages} pages to {args.output} ({size_mb:.2f} MiB)")


if __name__ == "__main__":
    main()
