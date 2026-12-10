"""Shared classical 3Blue1Brown dark theme, semantic palette, and slide layout helpers."""
from __future__ import annotations

import textwrap
import manim as m
from manim_slides import Slide

# Classical 3Blue1Brown dark palette + semantic role colors from PRESENTATION_SPEC.md
BG_COLOR = m.BLACK
CARD_BG = "#0F141D"
CARD_BORDER = "#2B3648"
TEXT_PRIMARY = "#F0F4F8"
TEXT_MUTED = "#9AA7B8"
RULE_COLOR = "#2C384B"

EXEC_COLOR = m.BLUE_C       # #58C4DD - execution & production phases
EXEC_FILL = "#0D2030"

QA_COLOR = "#F0A840"        # amber/orange - adversarial QA & referee checks
QA_FILL = "#2B1E0B"

HUMAN_COLOR = m.GREEN_C     # #83C167 - human interventions & trust anchor
HUMAN_FILL = "#0F2617"

ERROR_COLOR = m.RED_C       # #FC6255 - singularities, bugs, rejected methods
ERROR_FILL = "#2E1214"

MATH_YELLOW = "#F4D03F"     # warm 3b1b yellow accent
TEAL_ACCENT = m.TEAL_C      # #5CD0B3
PURPLE_ACCENT = m.PURPLE_A

FONT_SANS = "Inter"
FONT_MONO = "Noto Sans Mono"

# Verbatim quote for Slide D.1 from Terence Tao (What's new, Nov. 20, 2026)
TAO_QUOTE_TEXT = (
    '"The increasing capability of AI tools in mathematics runs the risk of decoupling '
    "the explicit and implicit goals from each other. It could soon be possible to "
    "generate AI solutions to problems which may be technically correct, but which do "
    "not adequately cite their influences; do not highlight the main ideas and "
    "difficulties; do not suggest insights or future directions; and do not train "
    'their human authors to become more skilled in the subject."'
)

SAFE_X_MIN = -6.55
SAFE_X_MAX = 6.55
HEADER_DIVIDER_Y = 2.38
CONTENT_TOP_Y = 2.18
CONTENT_BOTTOM_Y = -3.65

MATH_TEMPLATE = m.TexTemplate()
MATH_TEMPLATE.add_to_preamble(r"\usepackage{amsmath,amssymb,mathtools}")


def guard_no_em_dash(text: str, *, is_tex: bool = False) -> str:
    """Enforce zero em-dashes in all rendered slide copy."""
    if "\u2014" in text:
        raise ValueError(f"Em-dash found in slide text: {text!r}")
    if is_tex and "---" in text:
        raise ValueError(f"LaTeX em-dash '---' found in slide TeX: {text!r}")
    return text


def ui_text(
    text: str,
    *,
    font_size: float = 20,
    color: str = TEXT_PRIMARY,
    weight: str = m.NORMAL,
    font: str = FONT_SANS,
    line_spacing: float = 1.15,
) -> m.Text:
    """Create clean sans-serif UI text guarded against em-dashes."""
    guard_no_em_dash(text)
    return m.Text(
        text,
        font=font,
        font_size=font_size,
        color=color,
        weight=weight,
        line_spacing=line_spacing,
    )


def ui_tex(
    tex: str,
    *,
    font_size: float = 26,
    color: str = TEXT_PRIMARY,
) -> m.Tex:
    """Create LaTeX text guarded against em-dashes."""
    guard_no_em_dash(tex, is_tex=True)
    return m.Tex(tex, font_size=font_size, color=color, tex_template=MATH_TEMPLATE)


def math_tex(
    *tex_strings: str,
    font_size: float = 32,
    color: str = TEXT_PRIMARY,
) -> m.MathTex:
    """Create LaTeX display math guarded against em-dashes."""
    for s in tex_strings:
        guard_no_em_dash(s, is_tex=True)
    return m.MathTex(*tex_strings, font_size=font_size, color=color, tex_template=MATH_TEMPLATE)


def make_pill(
    label: str,
    *,
    color: str = EXEC_COLOR,
    fill_color: str = EXEC_FILL,
    font_size: float = 15,
    pad_x: float = 0.18,
    pad_y: float = 0.08,
    dashed: bool = False,
) -> m.VGroup:
    """Create a crisp rounded tag pill."""
    txt = ui_text(label, font_size=font_size, color=color, weight=m.BOLD)
    box = m.RoundedRectangle(
        corner_radius=0.12,
        width=txt.width + 2 * pad_x,
        height=txt.height + 2 * pad_y,
        stroke_color=color,
        stroke_width=1.6,
        fill_color=fill_color,
        fill_opacity=0.92,
    )
    if dashed:
        box = m.DashedVMobject(box, num_dashes=22, dashed_ratio=0.6)
    txt.move_to(box.get_center())
    return m.VGroup(box, txt)


def make_card(
    width: float,
    height: float,
    *,
    border_color: str = CARD_BORDER,
    fill_color: str = CARD_BG,
    fill_opacity: float = 0.94,
    stroke_width: float = 1.8,
    corner_radius: float = 0.14,
    dashed: bool = False,
) -> m.VMobject:
    """Create a dark 3b1b-style content card rectangle."""
    rect = m.RoundedRectangle(
        corner_radius=corner_radius,
        width=width,
        height=height,
        stroke_color=border_color,
        stroke_width=stroke_width,
        fill_color=fill_color,
        fill_opacity=fill_opacity,
    )
    if dashed:
        return m.DashedVMobject(rect, num_dashes=36, dashed_ratio=0.62)
    return rect


def build_header(
    section_tag: str,
    title_str: str,
    slide_index: int,
    total_slides: int = 10,
    *,
    accent: str = EXEC_COLOR,
    fill_color: str = EXEC_FILL,
    use_tex_title: bool = False,
) -> tuple[m.VGroup, m.Mobject, m.Line]:
    """Build a uniform top header bar: section pill, progress indicator, topic-sentence title, rule."""
    pill = make_pill(section_tag, color=accent, fill_color=fill_color, font_size=14)
    pill.to_edge(m.UP, buff=0.22).align_to(m.LEFT * abs(SAFE_X_MIN), m.LEFT)

    # Subtle slide progress dots + author attribution + counter at top right
    dots = m.VGroup()
    for idx in range(1, total_slides + 1):
        is_active = idx == slide_index
        dot = m.Dot(
            radius=0.055 if is_active else 0.036,
            color=accent if is_active else RULE_COLOR,
        )
        dots.add(dot)
    dots.arrange(m.RIGHT, buff=0.085)
    byline = ui_text("by Carlos Silva", font_size=14, color=TEXT_MUTED)
    counter = ui_text(f"{slide_index}/{total_slides}", font_size=14, color=TEXT_MUTED)
    progress = m.VGroup(dots, byline, counter).arrange(m.RIGHT, buff=0.18)
    progress.move_to([SAFE_X_MAX - progress.width / 2, pill.get_center()[1], 0])

    top_row = m.VGroup(pill, progress)

    if use_tex_title:
        guard_no_em_dash(title_str, is_tex=True)
        title = m.Tex(
            rf"\parbox{{16.2cm}}{{\raggedright {title_str}}}",
            font_size=28,
            color=TEXT_PRIMARY,
            tex_template=MATH_TEMPLATE,
        )
    else:
        guard_no_em_dash(title_str)
        wrapped = title_str if "\n" in title_str else textwrap.fill(title_str, width=86)
        title = m.Text(
            wrapped,
            font=FONT_SANS,
            font_size=20,
            color=TEXT_PRIMARY,
            weight=m.SEMIBOLD,
            line_spacing=1.15,
        )

    max_w = SAFE_X_MAX - SAFE_X_MIN
    if title.width > max_w:
        title.scale_to_fit_width(max_w)
    if title.height > 0.90:
        title.scale_to_fit_height(0.90)

    title.next_to(pill, m.DOWN, buff=0.12, aligned_edge=m.LEFT)
    title.set_x(SAFE_X_MIN + title.width / 2)

    divider = m.Line(
        [SAFE_X_MIN, HEADER_DIVIDER_Y, 0],
        [SAFE_X_MAX, HEADER_DIVIDER_Y, 0],
        stroke_color=RULE_COLOR,
        stroke_width=1.4,
    )
    return top_row, title, divider


class BaseDeckSlide(Slide):
    """Base Slide class configured for 3b1b dark theme and reliable Qt reverse playback."""

    skip_reversing = False
    max_duration_before_split_reverse = None
    wait_time_between_slides = 0.08
    wait_between_looping_slides = False

    def setup(self) -> None:
        self.camera.background_color = BG_COLOR
        super().setup()

    def intro_header(
        self,
        section_tag: str,
        title_str: str,
        slide_index: int,
        *,
        accent: str = EXEC_COLOR,
        fill_color: str = EXEC_FILL,
        use_tex_title: bool = False,
    ) -> m.VGroup:
        top_row, title, divider = build_header(
            section_tag,
            title_str,
            slide_index,
            accent=accent,
            fill_color=fill_color,
            use_tex_title=use_tex_title,
        )
        self.play(
            m.FadeIn(top_row, shift=m.DOWN * 0.08),
            m.FadeIn(title, shift=m.DOWN * 0.08),
            m.Create(divider),
            run_time=0.55,
        )
        self.next_slide()
        return m.VGroup(top_row, title, divider)
