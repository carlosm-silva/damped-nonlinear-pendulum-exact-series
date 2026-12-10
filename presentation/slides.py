"""Main Manim Slides presentation deck for PHYS 530 Theoretical Mechanics.

Render all slides (2560x1440 @ 60fps):
    ../../.venv/bin/manim-slides render --quality p slides.py \
        TitleSlide SlideA1 SlideB1 SlideB2 SlideB3 SlideB4 SlideB5 SlideB6 SlideC1 SlideC2 SlideD1

Present with Qt presenter:
    ../../.venv/bin/manim-slides present \
        TitleSlide SlideA1 SlideB1 SlideB2 SlideB3 SlideB4 SlideB5 SlideB6 SlideC1 SlideC2 SlideD1
"""
from __future__ import annotations

from part_ab import (
    build_slide_a1,
    build_slide_b1,
    build_slide_b2,
    build_slide_b3,
    build_slide_b4,
    build_slide_b5,
    build_slide_b6,
    build_title_slide,
)
from part_cd import (
    build_slide_c1,
    build_slide_c2,
    build_slide_d1,
)
from theme import BaseDeckSlide


class TitleSlide(BaseDeckSlide):
    def construct(self) -> None:
        build_title_slide(self)


class SlideA1(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_a1(self)


class SlideB1(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b1(self)


class SlideB2(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b2(self)


class SlideB3(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b3(self)


class SlideB4(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b4(self)


class SlideB5(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b5(self)


class SlideB6(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_b6(self)


class SlideC1(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_c1(self)


class SlideC2(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_c2(self)


class SlideD1(BaseDeckSlide):
    def construct(self) -> None:
        build_slide_d1(self)


SCENES_ORDER = [
    "TitleSlide",
    "SlideA1",
    "SlideB1",
    "SlideB2",
    "SlideB3",
    "SlideB4",
    "SlideB5",
    "SlideB6",
    "SlideC1",
    "SlideC2",
    "SlideD1",
]
