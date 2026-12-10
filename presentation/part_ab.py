"""Slide builders for Title Slide and Parts A-B."""
from __future__ import annotations

import numpy as np
import manim as m

from assets_helper import (
    brand_badge,
    disk_icon,
    omega_being,
    padlock_icon,
    speech_bubble,
    warrior_core_icon,
)
from pendulum_math import make_pendulum_interpolator, solve_pendulum_trajectory
from theme import (
    CARD_BG,
    CARD_BORDER,
    ERROR_COLOR,
    ERROR_FILL,
    EXEC_COLOR,
    EXEC_FILL,
    FONT_MONO,
    HUMAN_COLOR,
    HUMAN_FILL,
    MATH_YELLOW,
    QA_COLOR,
    QA_FILL,
    SAFE_X_MIN,
    TEAL_ACCENT,
    TEXT_MUTED,
    TEXT_PRIMARY,
    BaseDeckSlide,
    make_card,
    make_pill,
    math_tex,
    ui_tex,
    ui_text,
)


def _bullet_list(
    items: list[str],
    *,
    font_size: float = 15,
    color: str = TEXT_PRIMARY,
    bullet_color: str = EXEC_COLOR,
    max_width: float = 5.6,
    buff: float = 0.14,
) -> m.VGroup:
    rows = m.VGroup()
    for text in items:
        dot = m.Dot(radius=0.045, color=bullet_color)
        lbl = ui_text(text, font_size=font_size, color=color, line_spacing=1.12)
        if lbl.width > max_width - 0.3:
            lbl.scale_to_fit_width(max_width - 0.3)
        row = m.VGroup(dot, lbl).arrange(m.RIGHT, buff=0.14, aligned_edge=m.UP)
        dot.shift(m.DOWN * 0.08)
        rows.add(row)
    rows.arrange(m.DOWN, buff=buff, aligned_edge=m.LEFT)
    return rows


def build_title_slide(scene: BaseDeckSlide) -> None:
    """Title Slide (Slide 0): damped phase portrait + pendulum hanging gently until Next."""
    scene.next_slide(auto_next=True)
    _, th_pts, p_pts = solve_pendulum_trajectory(2.45, 0.55, 0.28, 22.0, num_points=900)
    phase_axes = m.Axes(
        x_range=[-3.0, 3.0, 1.0],
        y_range=[-2.4, 2.4, 0.8],
        x_length=4.3,
        y_length=3.4,
        axis_config={"color": "#263244", "stroke_width": 1.4, "include_tip": False},
    ).move_to([4.25, 0.35, 0])

    phase_pts = [phase_axes.c2p(th, p) for th, p in zip(th_pts, p_pts)]
    phase_curve = m.VMobject(stroke_color=EXEC_COLOR, stroke_width=2.4, stroke_opacity=0.78)
    phase_curve.set_points_as_corners(phase_pts)

    eq_dot = m.Dot(phase_axes.c2p(0, 0), radius=0.06, color=HUMAN_COLOR)
    phase_lbl = math_tex(r"(\theta, \dot{\theta})", font_size=22, color=TEXT_MUTED)
    phase_lbl.next_to(phase_axes, m.DOWN, buff=0.14)
    phase_bg = make_card(4.85, 4.25, border_color="#1D2736", fill_color="#070B12", fill_opacity=0.8)
    phase_bg.move_to([4.25, 0.25, 0])

    # Hanging pendulum under the phase card: settle to a positive turning point for seamless loop
    t_arr, th_arr, p_arr = solve_pendulum_trajectory(2.25, 0.0, 0.30, 16.0, num_points=1200)
    t_turn = 10.5
    for idx in range(len(t_arr) - 1):
        if t_arr[idx] > 9.5 and p_arr[idx] >= 0.0 and p_arr[idx + 1] < 0.0 and th_arr[idx] > 0.05:
            t_turn = float(t_arr[idx])
            break
    th_interp, _ = make_pendulum_interpolator(2.25, 0.0, 0.30, t_turn + 0.5)
    amp_hang = float(th_interp(t_turn))

    pend_pivot = np.array([4.25, -2.18, 0.0])
    pend_support = m.Line(
        pend_pivot + m.LEFT * 0.45,
        pend_pivot + m.RIGHT * 0.45,
        stroke_color=TEXT_MUTED,
        stroke_width=2.0,
    )
    pivot_dot = m.Dot(pend_pivot, radius=0.05, color=TEXT_MUTED)
    rod_len = 1.05

    t_track = m.ValueTracker(0.0)
    pend_rod = m.always_redraw(
        lambda: m.Line(
            pend_pivot,
            pend_pivot
            + rod_len
            * np.array(
                [
                    np.sin(float(th_interp(t_track.get_value()))),
                    -np.cos(float(th_interp(t_track.get_value()))),
                    0.0,
                ]
            ),
            stroke_color=TEAL_ACCENT,
            stroke_width=2.4,
            stroke_opacity=0.88,
        )
    )
    pend_bob = m.always_redraw(
        lambda: m.Dot(
            pend_pivot
            + rod_len
            * np.array(
                [
                    np.sin(float(th_interp(t_track.get_value()))),
                    -np.cos(float(th_interp(t_track.get_value()))),
                    0.0,
                ]
            ),
            radius=0.11,
            color=MATH_YELLOW,
        )
    )

    # Left title card text block
    course_pill = make_pill(
        "PHYS 530: THEORETICAL MECHANICS  |  DECEMBER 2026",
        color=EXEC_COLOR,
        fill_color=EXEC_FILL,
        font_size=14,
    )
    title_l1 = ui_text(
        'Using LLM Agents to Solve a "300-Year-Old Open Problem":',
        font_size=28,
        color=TEXT_PRIMARY,
        weight=m.BOLD,
    )
    title_l2 = ui_text(
        "An Agentic Workflow Study on the Damped Nonlinear Pendulum",
        font_size=24,
        color=EXEC_COLOR,
        weight=m.SEMIBOLD,
    )
    for mob in (title_l1, title_l2):
        if mob.width > 8.1:
            mob.scale_to_fit_width(8.1)

    rule = m.Line([0, 0, 0], [7.8, 0, 0], stroke_color=EXEC_COLOR, stroke_width=2.0)

    author = ui_text("Carlos Silva", font_size=22, color=TEXT_PRIMARY, weight=m.BOLD)
    affil = ui_text(
        "Institute of Physics at The Pennsylvania State University",
        font_size=17,
        color=TEXT_MUTED,
    )
    instructor = ui_text(
        "Instructor: Prof. Anna Sta\u015bto",
        font_size=16,
        color=TEXT_MUTED,
    )
    repo_pill = make_pill(
        "github.com/carlosm-silva/damped-nonlinear-pendulum-exact-series",
        color=TEAL_ACCENT,
        fill_color="#091D1A",
        font_size=13,
    )

    left_stack = m.VGroup(
        course_pill,
        m.VGroup(title_l1, title_l2).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT),
        rule,
        m.VGroup(author, affil, instructor).arrange(m.DOWN, buff=0.08, aligned_edge=m.LEFT),
        repo_pill,
    ).arrange(m.DOWN, buff=0.34, aligned_edge=m.LEFT)
    left_stack.move_to([-2.3, 0.0, 0])
    left_stack.align_to(m.LEFT * abs(SAFE_X_MIN), m.LEFT)

    scene.play(
        m.FadeIn(phase_bg),
        m.Create(phase_axes),
        m.FadeIn(eq_dot),
        m.FadeIn(phase_lbl),
        m.FadeIn(course_pill, shift=m.DOWN * 0.12),
        run_time=0.55,
    )
    scene.add(pend_support, pivot_dot, pend_rod, pend_bob)
    scene.play(
        m.FadeIn(title_l1, shift=m.RIGHT * 0.15),
        m.FadeIn(title_l2, shift=m.RIGHT * 0.15),
        m.Create(rule),
        m.Create(phase_curve),
        t_track.animate.set_value(t_turn),
        run_time=2.5,
        rate_func=m.smooth,
    )
    pend_rod.clear_updaters()
    pend_bob.clear_updaters()
    scene.play(
        m.FadeIn(author, shift=m.UP * 0.1),
        m.FadeIn(affil, shift=m.UP * 0.1),
        m.FadeIn(instructor, shift=m.UP * 0.1),
        m.FadeIn(repo_pill, shift=m.UP * 0.1),
        run_time=0.75,
    )
    # Automatically enter seamless hanging pendulum loop until user presses Next
    scene.next_slide(loop=True)

    hang_phase = m.ValueTracker(0.0)
    hang_rod = m.always_redraw(
        lambda: m.Line(
            pend_pivot,
            pend_pivot
            + rod_len
            * np.array(
                [
                    np.sin(amp_hang * np.cos(hang_phase.get_value())),
                    -np.cos(amp_hang * np.cos(hang_phase.get_value())),
                    0.0,
                ]
            ),
            stroke_color=TEAL_ACCENT,
            stroke_width=2.4,
            stroke_opacity=0.88,
        )
    )
    hang_bob = m.always_redraw(
        lambda: m.Dot(
            pend_pivot
            + rod_len
            * np.array(
                [
                    np.sin(amp_hang * np.cos(hang_phase.get_value())),
                    -np.cos(amp_hang * np.cos(hang_phase.get_value())),
                    0.0,
                ]
            ),
            radius=0.11,
            color=MATH_YELLOW,
        )
    )
    scene.remove(pend_rod, pend_bob)
    scene.add(hang_rod, hang_bob)
    scene.play(hang_phase.animate.set_value(2 * np.pi), run_time=3.4, rate_func=m.linear)
    hang_rod.clear_updaters()
    hang_bob.clear_updaters()


def build_slide_a1(scene: BaseDeckSlide) -> None:
    """Slide A.1 (Slide 1): 1 box per click for OpenAI and Claude, then toolkit, then shift."""
    scene.intro_header(
        "A.1  WHY TEST LLM AGENTS NOW",
        "Late-2026 machine-verified proofs of Navier-Stokes and the Riemann Hypothesis turn agent orchestration into a practical skill for physicists.",
        1,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    # Click 1: Sept 8 OpenAI Navier-Stokes milestone
    tl_left = m.Line([-5.8, 1.85, 0], [0.0, 1.85, 0], color=EXEC_COLOR, stroke_width=2.4)
    d1 = m.Dot([-3.15, 1.85, 0], radius=0.09, color=EXEC_COLOR)
    t1_lbl = ui_text("Sept 8, 2026", font_size=15, color=EXEC_COLOR, weight=m.BOLD).next_to(d1, m.UP, buff=0.08)

    c1 = make_card(5.85, 1.82, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    c1.move_to([-3.15, 0.65, 0])
    c1_h = ui_text("OpenAI: 3D Navier-Stokes Singularity", font_size=18, color=EXEC_COLOR, weight=m.BOLD)
    c1_b = ui_text("Finite-time blowup (forced 3D incompressible)", font_size=15, color=TEXT_PRIMARY)
    c1_m = make_pill("Lean Kernel Arena: 28.6M lines | 126,468 declarations", color=TEAL_ACCENT, fill_color="#091D1A", font_size=13)
    c1_g = m.VGroup(c1_h, c1_b, c1_m).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT)
    if c1_g.width > 5.4:
        c1_g.scale_to_fit_width(5.4)
    c1_g.move_to(c1.get_center())

    scene.play(
        m.Create(tl_left),
        m.FadeIn(d1, t1_lbl),
        m.FadeIn(c1, c1_g, shift=m.UP * 0.12),
        run_time=0.7,
    )
    scene.next_slide()

    # Click 2: Nov 20-21 Levent Alpoge + Claude RH & GRH milestone
    tl_right = m.Arrow([0.0, 1.85, 0], [5.8, 1.85, 0], color=EXEC_COLOR, stroke_width=2.4, tip_length=0.2, buff=0)
    d2 = m.Dot([3.15, 1.85, 0], radius=0.09, color=QA_COLOR)
    t2_lbl = ui_text("Nov 20-21, 2026", font_size=15, color=QA_COLOR, weight=m.BOLD).next_to(d2, m.UP, buff=0.08)

    c2 = make_card(5.85, 1.82, border_color=QA_COLOR, fill_color=QA_FILL)
    c2.move_to([3.15, 0.65, 0])
    c2_h = ui_text("Levent Alp\u00f6ge + Claude: RH & GRH", font_size=18, color=QA_COLOR, weight=m.BOLD)
    c2_b = ui_text("17M lines of Lean 4, certified by Lean FRO & Mathlib", font_size=15, color=TEXT_PRIMARY)
    c2_m = make_pill("Clay Prize formal timelines notwithstanding", color=TEXT_MUTED, fill_color=CARD_BG, font_size=13)
    c2_g = m.VGroup(c2_h, c2_b, c2_m).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT)
    if c2_g.width > 5.4:
        c2_g.scale_to_fit_width(5.4)
    c2_g.move_to(c2.get_center())

    scene.play(
        m.Create(tl_right),
        m.FadeIn(d2, t2_lbl),
        m.FadeIn(c2, c2_g, shift=m.UP * 0.12),
        run_time=0.7,
    )
    scene.next_slide()

    # Click 3: Usual Physicist's Toolkit
    tk_title = ui_text("The Physicist's Toolkit Shift", font_size=19, color=TEXT_MUTED, weight=m.SEMIBOLD)
    tk_title.move_to([0, -0.78, 0])

    def _toolkit_box(label: str, sub: str, color: str, fill: str) -> m.VGroup:
        rect = make_card(3.45, 1.15, border_color=color, fill_color=fill)
        t1 = ui_text(label, font_size=18, color=color, weight=m.BOLD)
        t2 = ui_text(sub, font_size=13, color=TEXT_MUTED)
        grp = m.VGroup(t1, t2).arrange(m.DOWN, buff=0.06)
        grp.move_to(rect.get_center())
        return m.VGroup(rect, grp)

    box_pen = _toolkit_box("Pen & Paper", "Analytic derivations", TEXT_PRIMARY, CARD_BG)
    plus_1 = ui_text("+", font_size=28, color=TEXT_MUTED, weight=m.BOLD)
    box_num = _toolkit_box("Numerical Coding", "Simulation & solvers", TEAL_ACCENT, "#091D1A")
    pair_initial = m.VGroup(box_pen, plus_1, box_num).arrange(m.RIGHT, buff=0.28)
    pair_initial.move_to([0, -1.72, 0])

    scene.play(m.FadeIn(tk_title), m.FadeIn(pair_initial, shift=m.UP * 0.12), run_time=0.7)
    scene.next_slide()

    # Click 4: Shift left and add Agent Orchestration
    plus_2 = ui_text("+", font_size=28, color=HUMAN_COLOR, weight=m.BOLD)
    box_agt = _toolkit_box("Agent Orchestration", "Specs, audits & Lean proofs", HUMAN_COLOR, HUMAN_FILL)
    full_row = m.VGroup(
        box_pen.copy(),
        plus_1.copy(),
        box_num.copy(),
        plus_2,
        box_agt,
    ).arrange(m.RIGHT, buff=0.25)
    full_row.move_to([0, -1.72, 0])

    takeaway = make_pill(
        "Practical shift: framing problems, guarding against errors, cross-checking independent tools",
        color=EXEC_COLOR,
        fill_color=EXEC_FILL,
        font_size=15,
    )
    takeaway.move_to([0, -2.92, 0])

    scene.play(
        pair_initial.animate.move_to(m.VGroup(full_row[0], full_row[1], full_row[2]).get_center()),
        run_time=0.55,
    )
    scene.play(
        m.FadeIn(plus_2, shift=m.LEFT * 0.1),
        m.FadeIn(box_agt, shift=m.LEFT * 0.2),
        run_time=0.65,
    )
    scene.play(
        m.Indicate(box_agt[0], color=HUMAN_COLOR, scale_factor=1.03),
        m.FadeIn(takeaway, shift=m.UP * 0.1),
        run_time=0.6,
    )


def build_slide_b1(scene: BaseDeckSlide) -> None:
    """Slide B.1 (Slide 2): Large ODE click, slower looping helix lift click, stop click, 1 card/click."""
    scene.intro_header(
        "B.1  TARGET PROBLEM & LIFT",
        "Lifting the damped pendulum angle to the real line and welcoming slow exact series gave agents a crisp, low-stakes research target.",
        2,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    # Click 1: Larger, prominently readable two-line physical IVP card
    ode_card = make_card(6.45, 1.46, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    ode_card.move_to([-3.25, 1.42, 0])
    ode_main = math_tex(
        r"\ddot{\theta} + a\dot{\theta} + b\sin\theta = 0",
        font_size=34,
        color=MATH_YELLOW,
    )
    ode_ic = math_tex(
        r"\theta(t_0)=\theta_0,\quad \dot{\theta}(t_0)=v_0 \qquad (a\ge 0,\; b>0)",
        font_size=22,
        color=TEXT_PRIMARY,
    )
    ode_grp = m.VGroup(ode_main, ode_ic).arrange(m.DOWN, buff=0.14)
    if ode_grp.width > 6.0:
        ode_grp.scale_to_fit_width(6.0)
    ode_grp.move_to(ode_card.get_center())

    scene.play(m.FadeIn(ode_card, ode_grp, shift=m.UP * 0.12), run_time=0.7)
    scene.next_slide(auto_next=True)

    # Click 2: Slower looping S^1 pendulum + R universal-cover helix
    t_max = 10.5
    th_fn, _ = make_pendulum_interpolator(0.0, 3.25, 0.14, t_max)
    t_val = m.ValueTracker(0.0)

    s1_center = np.array([-3.35, -1.38, 0.0])
    s1_radius = 1.10
    s1_ring = m.Circle(radius=s1_radius, stroke_color=CARD_BORDER, stroke_width=2.0).move_to(s1_center)
    s1_pivot = m.Dot(s1_center, radius=0.055, color=TEXT_MUTED)
    s1_label = math_tex(r"S^1\ (\theta \bmod 2\pi)", font_size=22, color=TEXT_MUTED).next_to(s1_ring, m.DOWN, buff=0.16)

    def _bob_pos() -> np.ndarray:
        th = float(th_fn(t_val.get_value()))
        return s1_center + s1_radius * np.array([np.sin(th), -np.cos(th), 0.0])

    pend_rod = m.always_redraw(lambda: m.Line(s1_center, _bob_pos(), stroke_color=TEXT_PRIMARY, stroke_width=2.6))
    pend_bob = m.always_redraw(lambda: m.Dot(_bob_pos(), radius=0.12, color=MATH_YELLOW))
    theta_prefix = math_tex(r"\theta(t) = ", font_size=24, color=EXEC_COLOR)
    theta_num = m.DecimalNumber(float(th_fn(0.0)), num_decimal_places=2, font_size=24, color=EXEC_COLOR)
    theta_suffix = math_tex(r"\text{rad}", font_size=24, color=EXEC_COLOR)
    theta_readout = m.VGroup(theta_prefix, theta_num, theta_suffix).arrange(m.RIGHT, buff=0.08)
    theta_readout.next_to(s1_ring, m.UP, buff=0.14)
    theta_num.add_updater(lambda d: d.set_value(float(th_fn(t_val.get_value()))))

    helix_center_x = 3.15
    base_y = -2.42
    rx, ry = 1.45, 0.42
    z_scale = 0.24

    def _helix_pt(theta: float) -> np.ndarray:
        return np.array([helix_center_x + rx * np.sin(theta), base_y + z_scale * theta - ry * np.cos(theta), 0.0])

    def _base_pt(theta: float) -> np.ndarray:
        return np.array([helix_center_x + rx * np.sin(theta), base_y - ry * np.cos(theta), 0.0])

    base_ellipse = m.Ellipse(
        width=2 * rx,
        height=2 * ry,
        stroke_color=TEAL_ACCENT,
        stroke_width=2.2,
    ).move_to([helix_center_x, base_y, 0])
    base_lbl = math_tex(r"S^1", font_size=24, color=TEAL_ACCENT).next_to(base_ellipse, m.LEFT, buff=0.18)

    r_axis_x = helix_center_x + rx + 0.55
    r_axis = m.Arrow(
        [r_axis_x, base_y, 0],
        [r_axis_x, base_y + z_scale * 14.8, 0],
        color=EXEC_COLOR,
        stroke_width=2.2,
        tip_length=0.18,
        buff=0,
    )
    r_axis_lbl = math_tex(r"\mathbb{R}", font_size=26, color=EXEC_COLOR).next_to(r_axis.get_end(), m.UP, buff=0.06)
    ticks = m.VGroup()
    for mult, lbl_str in [(0, "0"), (2 * np.pi, r"2\pi"), (4 * np.pi, r"4\pi")]:
        yt = base_y + z_scale * mult
        tk = m.Line([r_axis_x - 0.08, yt, 0], [r_axis_x + 0.08, yt, 0], stroke_color=EXEC_COLOR, stroke_width=1.8)
        lb = math_tex(lbl_str, font_size=20, color=TEXT_MUTED).next_to(tk, m.RIGHT, buff=0.08)
        ticks.add(m.VGroup(tk, lb))

    guide_thetas = np.linspace(0, 4.35 * np.pi, 260)
    helix_guide = m.VMobject(stroke_color=EXEC_COLOR, stroke_width=1.4, stroke_opacity=0.25)
    helix_guide.set_points_as_corners([_helix_pt(th) for th in guide_thetas])

    def _traced_helix() -> m.VMobject:
        cur_t = max(0.02, float(t_val.get_value()))
        ts = np.linspace(0.0, cur_t, max(12, int(cur_t * 28)))
        pts = [_helix_pt(float(th_fn(s))) for s in ts]
        curve = m.VMobject(stroke_color=EXEC_COLOR, stroke_width=3.2)
        curve.set_points_as_corners(pts)
        return curve

    helix_trace = m.always_redraw(_traced_helix)
    helix_dot = m.always_redraw(lambda: m.Dot(_helix_pt(float(th_fn(t_val.get_value()))), radius=0.095, color=MATH_YELLOW))
    base_dot = m.always_redraw(lambda: m.Dot(_base_pt(float(th_fn(t_val.get_value()))), radius=0.08, color=TEAL_ACCENT))
    proj_ray = m.always_redraw(
        lambda: m.DashedLine(
            _helix_pt(float(th_fn(t_val.get_value()))),
            _base_pt(float(th_fn(t_val.get_value()))),
            stroke_color=MATH_YELLOW,
            stroke_width=1.6,
            dash_length=0.08,
        )
    )

    helix_caption = ui_tex(
        r"Universal cover lift $\theta: \mathbb{R} \to \mathbb{R}$ (no $2\pi$ jumps)",
        font_size=20,
        color=TEXT_PRIMARY,
    ).move_to([helix_center_x + 0.25, -3.22, 0])

    pendulum_group = m.VGroup(s1_ring, s1_pivot, s1_label)
    scene.play(
        m.FadeIn(pendulum_group),
        m.Create(base_ellipse),
        m.FadeIn(base_lbl, r_axis, r_axis_lbl, ticks, helix_guide, helix_caption),
        run_time=0.65,
    )
    scene.next_slide(loop=True)
    scene.add(pend_rod, pend_bob, theta_readout, helix_trace, proj_ray, base_dot, helix_dot)
    scene.play(t_val.animate.set_value(t_max), run_time=7.8, rate_func=m.linear)
    scene.wait(0.8)

    for mob in (pend_rod, pend_bob, theta_num, helix_trace, proj_ray, base_dot, helix_dot):
        mob.clear_updaters()

    scene.next_slide()

    # Click 3: Stop loop and remove swinging S^1 panel, leaving static helix on right
    scene.play(
        m.FadeOut(pendulum_group, pend_rod, pend_bob, theta_readout),
        run_time=0.45,
    )
    scene.next_slide()

    # Click 4: Card 1 - Accepted
    acc_card = make_card(6.45, 1.12, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    acc_card.move_to([-3.25, -0.08, 0])
    acc_h = ui_text("Accepted: Exact Deterministic Representations", font_size=16, color=HUMAN_COLOR, weight=m.BOLD)
    acc_b = ui_text(
        "Convergent series/integrals in finitely many ops; no sin(theta) approx.\nSundman-slow convergence allowed.",
        font_size=14,
        color=TEXT_PRIMARY,
    )
    acc_g = m.VGroup(acc_h, acc_b).arrange(m.DOWN, buff=0.06, aligned_edge=m.LEFT)
    if acc_g.width > 5.95:
        acc_g.scale_to_fit_width(5.95)
    acc_g.move_to(acc_card.get_center())

    scene.play(m.FadeIn(acc_card, acc_g, shift=m.UP * 0.1), run_time=0.55)
    scene.next_slide()

    # Click 5: Card 2 - Rejected
    rej_card = make_card(6.45, 1.02, border_color=ERROR_COLOR, fill_color=ERROR_FILL)
    rej_card.move_to([-3.25, -1.28, 0])
    rej_h = ui_text("Rejected: Numerical & Approximate Schemes", font_size=16, color=ERROR_COLOR, weight=m.BOLD)
    rej_b = ui_text("RK4 / iterative ODE steppers, truncated polynomials, small-angle linearizations.", font_size=14, color=TEXT_PRIMARY)
    rej_g = m.VGroup(rej_h, rej_b).arrange(m.DOWN, buff=0.06, aligned_edge=m.LEFT)
    if rej_g.width > 5.95:
        rej_g.scale_to_fit_width(5.95)
    rej_g.move_to(rej_card.get_center())

    scene.play(m.FadeIn(rej_card, rej_g, shift=m.UP * 0.1), run_time=0.55)
    scene.next_slide()

    # Click 6: Card 3 - Why Low Stakes?
    safe_card = make_card(6.45, 1.02, border_color=TEAL_ACCENT, fill_color="#091D1A")
    safe_card.move_to([-3.25, -2.44, 0])
    safe_h = ui_text("Why Low Stakes?", font_size=16, color=TEAL_ACCENT, weight=m.BOLD)
    safe_b = ui_text("Standard numerics solve every engineering need for Newton's 1687\npendulum; zero practical pressure or cake-stealing risk.", font_size=14, color=TEXT_PRIMARY)
    safe_g = m.VGroup(safe_h, safe_b).arrange(m.DOWN, buff=0.06, aligned_edge=m.LEFT)
    if safe_g.width > 5.95:
        safe_g.scale_to_fit_width(5.95)
    safe_g.move_to(safe_card.get_center())

    scene.play(m.FadeIn(safe_card, safe_g, shift=m.UP * 0.1), run_time=0.55)


def build_slide_b2(scene: BaseDeckSlide) -> None:
    """Slide B.2 (Slide 3): Warrior analogy & progressive structure addition."""
    scene.intro_header(
        "B.2  HARNESSES & ARCHITECTURE",
        "Using off-the-shelf consumer harnesses as ready-made armor and tools let me skip custom agent engineering.",
        3,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    center_pt = np.array([0.0, -0.55, 0.0])
    warrior_icon = warrior_core_icon(color=EXEC_COLOR, scale=1.0).move_to(center_pt)
    warrior_lbl = ui_text('LLM\n("The Warrior")', font_size=15, color=TEXT_PRIMARY, weight=m.BOLD)
    warrior_lbl.next_to(warrior_icon, m.DOWN, buff=0.14)

    shield_ring = m.DashedVMobject(
        m.RegularPolygon(n=8, radius=2.10, stroke_color=TEAL_ACCENT, stroke_width=2.0).move_to(center_pt),
        num_dashes=48,
        dashed_ratio=0.65,
    )
    harness_banner = make_pill(
        'Agent Harness ("Armor, Weapons & Training Ground")',
        color=TEAL_ACCENT,
        fill_color="#091D1A",
        font_size=15,
    ).move_to(center_pt + m.UP * 2.45)

    tool_specs = [
        ("File I/O", np.array([-3.55, 0.92, 0.0]), m.RIGHT),
        ("Shell / Terminal", np.array([3.55, 0.92, 0.0]), m.LEFT),
        ("Web & Database Search", np.array([-3.45, -1.45, 0.0]), m.RIGHT),
        ("Python & Lean Runners", np.array([3.45, -1.45, 0.0]), m.LEFT),
    ]
    tool_nodes = m.VGroup()
    tool_links = m.VGroup()
    for name, offset, anchor_side in tool_specs:
        pos = center_pt + offset
        pill = make_pill(name, color=EXEC_COLOR, fill_color=EXEC_FILL, font_size=16)
        pill.move_to(pos)
        end_pt = pill.get_edge_center(anchor_side) + anchor_side * 0.06
        dir_vec = end_pt - center_pt
        unit_vec = dir_vec / np.linalg.norm(dir_vec)
        link = m.Line(center_pt + unit_vec * 0.78, end_pt, stroke_color=EXEC_COLOR, stroke_width=1.8)
        tool_nodes.add(pill)
        tool_links.add(link)

    warrior_diagram = m.VGroup(shield_ring, harness_banner, tool_links, warrior_icon, warrior_lbl, tool_nodes)

    scene.play(
        m.FadeIn(warrior_icon, warrior_lbl, scale=0.9),
        m.Create(shield_ring),
        m.FadeIn(harness_banner, shift=m.DOWN * 0.1),
        run_time=0.75,
    )
    scene.play(
        m.LaggedStart(*[m.Create(l) for l in tool_links], lag_ratio=0.12),
        m.LaggedStart(*[m.FadeIn(n, scale=0.9) for n in tool_nodes], lag_ratio=0.12),
        run_time=0.85,
    )
    scene.next_slide()

    scene.play(
        warrior_diagram.animate.scale(0.66).move_to([-3.35, -0.5, 0]),
        run_time=0.7,
    )

    harnesses_card = make_card(6.05, 1.92, border_color=EXEC_COLOR, fill_color=CARD_BG)
    harnesses_card.move_to([3.3, 1.02, 0])
    h_title = ui_text("Three Unmodified Consumer Harnesses Used", font_size=17, color=EXEC_COLOR, weight=m.BOLD)
    b_anti = brand_badge("gemini", subtitle="Antigravity", icon_height=0.42)
    b_codex = brand_badge("openai", subtitle="Codex CLI", icon_height=0.42)
    b_claude = brand_badge("claude", subtitle="Claude Code", icon_height=0.42)
    badges_row = m.Group(b_anti, b_codex, b_claude).arrange(m.RIGHT, buff=0.16)
    if badges_row.width > 5.75:
        badges_row.scale_to_fit_width(5.75)
    h_title.move_to(harnesses_card.get_top() + m.DOWN * 0.34)
    badges_row.next_to(h_title, m.DOWN, buff=0.22)

    old_box = make_card(6.05, 0.70, border_color=ERROR_COLOR, fill_color=ERROR_FILL)
    old_box.move_to([3.3, -0.56, 0])
    old_txt = ui_text("Stage 2: Custom Agent Harness", font_size=17, color=TEXT_MUTED)
    old_txt.move_to(old_box.get_center())
    strike = m.Line(
        old_txt.get_left() + m.LEFT * 0.18,
        old_txt.get_right() + m.RIGHT * 0.18,
        stroke_color=ERROR_COLOR,
        stroke_width=3.2,
    )

    pivot_arr = m.Arrow([3.3, -0.96, 0], [3.3, -1.72, 0], color=HUMAN_COLOR, stroke_width=2.8, tip_length=0.20, buff=0)

    new_box = make_card(6.05, 1.44, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    new_box.move_to([3.3, -2.50, 0])
    new_h = ui_text("Progressive Structure Addition", font_size=18, color=HUMAN_COLOR, weight=m.BOLD)
    new_b = ui_text("Start bare, add verification structure\nonly when needed.", font_size=15, color=TEXT_PRIMARY)
    new_g = m.VGroup(new_h, new_b).arrange(m.DOWN, buff=0.10, aligned_edge=m.LEFT)
    new_g.move_to(new_box.get_center())

    scene.play(
        m.FadeIn(harnesses_card, h_title),
        m.FadeIn(badges_row, shift=m.UP * 0.1),
        run_time=0.75,
    )
    scene.play(m.FadeIn(old_box, old_txt), run_time=0.45)
    scene.play(m.Create(strike), run_time=0.4)
    scene.play(
        m.GrowArrow(pivot_arr),
        m.FadeIn(new_box, new_g, shift=m.UP * 0.1),
        run_time=0.75,
    )


def build_slide_b3(scene: BaseDeckSlide) -> None:
    """Slide B.3 (Slide 4): Prompt engineering with Omega-being and Claude prompt-architect."""
    scene.intro_header(
        "B.3  PROMPT DESIGN & MEMORY",
        "Delegating prompt design to Claude and an automated prompting skill turned short goals into unambiguous mathematical specifications.",
        4,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    omega_char = omega_being(height=1.85).move_to([-5.2, -1.05, 0])
    bubble = speech_bubble(
        '"do a literature review"',
        color=TEXT_PRIMARY,
        border_color=EXEC_COLOR,
        font_size=17,
        tail_dir=m.DOWN,
    )
    bubble.next_to(omega_char, m.UP, buff=0.22).shift(m.RIGHT * 0.35)

    scene.play(m.FadeIn(omega_char, shift=m.UP * 0.15), run_time=0.6)
    scene.play(m.FadeIn(bubble, scale=0.92), run_time=0.6)
    scene.next_slide()

    arr1 = m.Arrow(bubble.get_right() + m.RIGHT * 0.08, [-2.35, 0.45, 0], color=EXEC_COLOR, stroke_width=2.5, tip_length=0.18, buff=0.04)

    claude_card = make_card(3.9, 2.3, border_color="#E07A4B", fill_color="#22140D")
    claude_card.move_to([-0.3, 0.35, 0])
    c_badge = brand_badge("claude", subtitle="Sonnet 5.5 + prompt-architect", icon_height=0.50)
    if c_badge.width > 3.55:
        c_badge.scale_to_fit_width(3.55)
    c_badge.move_to(claude_card.get_top() + m.DOWN * 0.56)

    fw_pill = make_pill("27 frameworks | 7 intent categories", color=QA_COLOR, fill_color=QA_FILL, font_size=13)
    fw_pill.next_to(c_badge, m.DOWN, buff=0.22)
    c_note = ui_text("LLMs now design prompts at or\nabove human expert level", font_size=14, color=TEXT_MUTED)
    c_note.next_to(fw_pill, m.DOWN, buff=0.18)

    scene.play(
        m.GrowArrow(arr1),
        m.FadeIn(claude_card, c_badge, fw_pill, c_note, shift=m.RIGHT * 0.12),
        run_time=0.8,
    )
    scene.next_slide()

    arr2 = m.Arrow(claude_card.get_right() + m.RIGHT * 0.06, [2.15, 0.35, 0], color=EXEC_COLOR, stroke_width=2.5, tip_length=0.18, buff=0.04)

    spec_card = make_card(4.25, 3.05, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    spec_card.move_to([4.35, 0.55, 0])
    spec_h = ui_text("Structured Specification Card", font_size=16, color=EXEC_COLOR, weight=m.BOLD)
    spec_lines = m.VGroup(
        ui_text("1. Real lift theta: R -> R", font_size=14, color=TEXT_PRIMARY),
        ui_text("2. Allow Sundman-slow series", font_size=14, color=TEXT_PRIMARY),
        ui_text("3. Challenge open-problem claim", font_size=14, color=QA_COLOR),
        ui_text("...", font_size=16, color=TEXT_MUTED, weight=m.BOLD),
        ui_text("4. Separate full-text PDFs from abstracts", font_size=14, color=HUMAN_COLOR),
    ).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT)
    if spec_lines.width > 3.65:
        spec_lines.scale_to_fit_width(3.65)
    spec_inner = m.VGroup(spec_h, spec_lines).arrange(m.DOWN, buff=0.20, aligned_edge=m.LEFT)
    spec_inner.move_to(spec_card.get_center())

    disk_arr = m.DoubleArrow([4.35, -1.04, 0], [4.35, -1.82, 0], color=TEAL_ACCENT, stroke_width=2.5, tip_length=0.16, buff=0.02)
    disk = disk_icon(color=TEAL_ACCENT, scale=0.88).move_to([3.0, -2.42, 0])
    disk_lbl = m.VGroup(
        ui_text("Persistent File Memory", font_size=16, color=TEAL_ACCENT, weight=m.BOLD),
        ui_text("Auditable across sessions & models", font_size=13, color=TEXT_MUTED),
    ).arrange(m.DOWN, buff=0.05, aligned_edge=m.LEFT).next_to(disk, m.RIGHT, buff=0.22)
    disk_grp = m.VGroup(disk, disk_lbl).move_to([4.35, -2.42, 0])

    scene.play(
        m.GrowArrow(arr2),
        m.FadeIn(spec_card, spec_inner, shift=m.RIGHT * 0.12),
        run_time=0.8,
    )
    scene.play(
        m.GrowArrow(disk_arr),
        m.FadeIn(disk_grp, shift=m.UP * 0.1),
        run_time=0.65,
    )


def build_slide_b4(scene: BaseDeckSlide) -> None:
    """Slide B.4 (Slide 5): Taller 2nd-row cards + polished literature audit conclusion card."""
    scene.intro_header(
        "B.4  PHASE 1: LITERATURE & QA",
        "Gemini searched 164 papers while adversarial cross-checks and institutional library access caught flawed claims and cleared paywalls.",
        5,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    # Click 1: Automated Literature Discovery (Top strip)
    disc_card = make_card(12.9, 1.38, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    disc_card.move_to([0, 1.54, 0])

    gem_badge = brand_badge("gemini", subtitle="Gemini 4 (Antigravity)", icon_height=0.44)
    gem_badge.move_to([-4.6, 1.54, 0])

    db_names = ["arXiv", "OpenAlex", "Crossref", "zbMATH Open"]
    db_pills = m.VGroup(*[make_pill(n, color=TEAL_ACCENT, fill_color="#091D1A", font_size=14) for n in db_names])
    db_pills.arrange_in_grid(rows=2, cols=2, buff=0.12).move_to([-0.75, 1.54, 0])

    arr_dbs = m.Arrow(gem_badge.get_right() + m.RIGHT * 0.06, db_pills.get_left() + m.LEFT * 0.06, color=EXEC_COLOR, stroke_width=2.4, tip_length=0.16, buff=0)

    stats_card = make_card(4.2, 1.04, border_color=TEAL_ACCENT, fill_color=CARD_BG)
    stats_card.move_to([3.95, 1.54, 0])
    stats_txt = m.VGroup(
        ui_text("241 API + 21 web queries", font_size=15, color=EXEC_COLOR, weight=m.BOLD),
        ui_text("164 PDFs  |  124 cataloged works", font_size=15, color=TEXT_PRIMARY),
    ).arrange(m.DOWN, buff=0.08).move_to(stats_card.get_center())
    arr_stats = m.Arrow(db_pills.get_right() + m.RIGHT * 0.06, stats_card.get_left() + m.LEFT * 0.06, color=TEAL_ACCENT, stroke_width=2.4, tip_length=0.16, buff=0)

    scene.play(
        m.FadeIn(disc_card, gem_badge, db_pills, arr_dbs, stats_card, stats_txt, arr_stats, shift=m.DOWN * 0.08),
        run_time=0.8,
    )
    scene.next_slide()

    # Click 2: Taller Human-as-Librarian Bridge (Middle-Left, height = 2.48)
    lib_card = make_card(5.9, 2.48, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    lib_card.move_to([-3.5, -0.58, 0])
    lib_title = ui_text("Human-as-Librarian Bridge", font_size=17, color=HUMAN_COLOR, weight=m.BOLD)
    lib_title.move_to(lib_card.get_top() + m.DOWN * 0.34)

    lock_closed = padlock_icon(locked=True, color=ERROR_COLOR, scale=0.92)
    lock_open = padlock_icon(locked=False, color=HUMAN_COLOR, scale=0.92)
    lock_closed.move_to([-5.35, -0.36, 0])
    lock_open.move_to(lock_closed.get_center())
    paywall_lbl = ui_text("Paywalled PDFs", font_size=15, color=ERROR_COLOR).next_to(lock_closed, m.DOWN, buff=0.12)

    carlos_badge = make_pill("Carlos: GT & PSU Access", color=HUMAN_COLOR, fill_color=CARD_BG, font_size=15)
    carlos_badge.move_to([-2.4, -0.34, 0])
    scope_pill = make_pill(
        "Nov 19: welcome pendulum-specific conformal series",
        color=TEAL_ACCENT,
        fill_color="#091D1A",
        font_size=14,
    )
    if scope_pill.width > 5.35:
        scope_pill.scale_to_fit_width(5.35)
    scope_pill.move_to([-3.5, -1.36, 0])

    scene.play(
        m.FadeIn(lib_card, lib_title, lock_closed, paywall_lbl),
        run_time=0.5,
    )
    scene.play(
        m.FadeIn(carlos_badge, shift=m.LEFT * 0.1),
        m.ReplacementTransform(lock_closed, lock_open),
        paywall_lbl.animate.set_color(HUMAN_COLOR),
        m.FadeIn(scope_pill, shift=m.UP * 0.08),
        run_time=0.8,
    )
    scene.next_slide()

    # Click 3: Taller Adversarial Literature Cross-Check (Middle-Right, height = 2.48)
    qa_card = make_card(6.55, 2.48, border_color=QA_COLOR, fill_color=QA_FILL)
    qa_card.move_to([3.18, -0.58, 0])
    qa_title = ui_text("Adversarial Literature Cross-Check", font_size=17, color=QA_COLOR, weight=m.BOLD)
    qa_title.move_to(qa_card.get_top() + m.DOWN * 0.34)

    chk_gem = brand_badge("gemini", subtitle="Gemini 4", icon_height=0.40)
    chk_oai = brand_badge("openai", subtitle="GPT 6.x", icon_height=0.40)
    checkers = m.Group(chk_gem, chk_oai).arrange(m.DOWN, buff=0.16).move_to([1.02, -0.78, 0])
    if checkers.height > 1.62:
        checkers.scale_to_fit_height(1.62)

    critiques = m.VGroup(
        speech_bubble('"You missed this paper!"', border_color=QA_COLOR, font_size=14, max_width=3.85),
        speech_bubble('"Description conflicts with abstract!"', border_color=QA_COLOR, font_size=14, max_width=3.85),
        speech_bubble('"Abel-equation claim has algebra gap!"', border_color=ERROR_COLOR, font_size=14, max_width=3.85),
    ).arrange(m.DOWN, buff=0.12, aligned_edge=m.LEFT).move_to([4.18, -0.78, 0])
    if critiques.width > 4.15:
        critiques.scale_to_fit_width(4.15)

    scene.play(
        m.FadeIn(qa_card, qa_title, checkers, shift=m.LEFT * 0.1),
        run_time=0.55,
    )
    scene.play(
        m.LaggedStart(*[m.FadeIn(c, shift=m.LEFT * 0.12) for c in critiques], lag_ratio=0.18),
        run_time=0.85,
    )
    scene.next_slide()

    # Click 4: Literature Audit Conclusion card
    out_card = make_card(12.9, 1.24, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    out_card.move_to([0, -2.74, 0])
    out_h = ui_text("Literature Audit Conclusion", font_size=16, color=EXEC_COLOR, weight=m.BOLD)
    out_b = ui_text(
        "Exhaustive search found no closed-form solutions in prior literature; conformal time mapping\nemerged as the most promising path to a globally convergent exact series.",
        font_size=15,
        color=TEXT_PRIMARY,
        line_spacing=1.18,
    )
    if out_b.width > 12.2:
        out_b.scale_to_fit_width(12.2)
    out_g = m.VGroup(out_h, out_b).arrange(m.DOWN, buff=0.08, aligned_edge=m.LEFT)
    out_g.move_to(out_card.get_center()).align_to(out_card.get_left() + m.RIGHT * 0.35, m.LEFT)

    scene.play(m.FadeIn(out_card, out_g, shift=m.UP * 0.1), run_time=0.65)


def build_slide_b5(scene: BaseDeckSlide) -> None:
    """Slide B.5 (Slide 6): One click per box."""
    scene.intro_header(
        "B.5  PHASES 2-3: PRODUCTION",
        "Running an unmodified Codex baseline enabled GPT 6.2 Sol to produce the manuscript, precision code, and a 4,957-line Lean 4 proof.",
        6,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    # Click 1: Rank #1 + OpenAI GPT 6.2 Sol box
    rank_pill = make_pill("Rank #1: Conformal Series", color=TEAL_ACCENT, fill_color="#091D1A", font_size=15)
    rank_pill.move_to([-3.65, 1.58, 0])
    arr_in = m.Arrow([-3.65, 1.24, 0], [-3.65, 0.54, 0], color=EXEC_COLOR, stroke_width=2.6, tip_length=0.18, buff=0)

    sol_card = make_card(5.2, 2.85, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    sol_card.move_to([-3.65, -0.95, 0])
    sol_badge = brand_badge("openai", subtitle="GPT 6.2 Sol | unmodified Codex CLI", icon_height=0.58)
    if sol_badge.width > 4.8:
        sol_badge.scale_to_fit_width(4.8)
    sol_badge.move_to([-3.65, -0.18, 0])

    scene.play(
        m.FadeIn(rank_pill, shift=m.DOWN * 0.08),
        m.GrowArrow(arr_in),
        m.FadeIn(sol_card, sol_badge, shift=m.DOWN * 0.1),
        run_time=0.75,
    )
    scene.next_slide()

    # Click 2: Raw Baseline Surprise box
    surprise_box = make_card(4.65, 1.15, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    surprise_box.move_to([-3.65, -1.55, 0])
    surprise_txt = ui_text(
        "Raw baseline expected to fail:\npassed initial numerical checks\non the very first run!",
        font_size=14,
        color=TEXT_PRIMARY,
    ).move_to(surprise_box.get_center())

    scene.play(m.FadeIn(surprise_box, surprise_txt, shift=m.UP * 0.1), run_time=0.6)
    scene.next_slide()

    # Clicks 3, 4, 5: One click per deliverable box
    artifacts = [
        ("manuscript/EXACT_SERIES.pdf", "16-page mathematical proof (2 conformal series + bounds)", 1.25),
        ("python/scripts/pendulum_series.py", "75 to 115 digit mpmath evaluator & benchmarks", -0.35),
        ("lean-proof/Mechanics/", "4,957-line Lean 4 proof | 12 modules | 0 sorrys", -1.95),
    ]
    for idx, (path_str, desc_str, y_pos) in enumerate(artifacts):
        card = make_card(6.35, 1.28, border_color=EXEC_COLOR, fill_color=CARD_BG)
        card.move_to([3.15, y_pos, 0])
        p_txt = ui_text(path_str, font_size=16, color=EXEC_COLOR, weight=m.BOLD, font=FONT_MONO)
        d_txt = ui_text(desc_str, font_size=14, color=TEXT_PRIMARY)
        g = m.VGroup(p_txt, d_txt).arrange(m.DOWN, buff=0.08, aligned_edge=m.LEFT)
        if g.width > 5.95:
            g.scale_to_fit_width(5.95)
        g.move_to(card.get_center())
        arr = m.Arrow(
            sol_card.get_right() + m.RIGHT * 0.06,
            card.get_left() + m.LEFT * 0.06,
            color=EXEC_COLOR,
            stroke_width=2.3,
            tip_length=0.16,
            buff=0,
        )
        scene.play(
            m.GrowArrow(arr),
            m.FadeIn(card, g, shift=m.RIGHT * 0.15),
            run_time=0.6,
        )
        if idx < 2:
            scene.next_slide()

    loop_arc = m.CurvedArrow(
        [6.50, -1.95, 0],
        [6.50, 1.25, 0],
        angle=-0.26,
        color=QA_COLOR,
        stroke_width=2.4,
    )
    loop_lbl = make_pill("Internal Author-Reviewer Loop", color=QA_COLOR, fill_color=QA_FILL, font_size=13)
    loop_lbl.move_to([3.15, -3.02, 0])
    scene.play(m.Create(loop_arc), m.FadeIn(loop_lbl), run_time=0.6)


def build_slide_b6(scene: BaseDeckSlide) -> None:
    """Slide B.6 (Slide 7): Spacious 3-column referee cards above 2-pillar trust summary."""
    scene.intro_header(
        "B.6  PHASE 4: REFEREEING & KERNEL TRUST",
        "Three rival frontier referees caught a Python domain bug, enforced attributions, and paired with Lean's kernel to verify specification fidelity.",
        7,
        accent=QA_COLOR,
        fill_color=QA_FILL,
    )

    author_badge = brand_badge("openai", subtitle="Author: GPT 6.2 Sol (Codex)", icon_height=0.40)
    author_badge.move_to([0.0, 1.88, 0])

    ref_specs = [
        (
            "openai",
            "Sol (Codex)",
            "Scope priority vs.\nPoincar\u00e9, Wang & Mittag-Leffler",
            "Added Mittag-Leffler appendix",
            QA_COLOR,
            QA_FILL,
            -4.35,
            None,
        ),
        (
            "gemini",
            "Carbon (Antigravity, 2x)",
            "Bug: Python rejects valid\nnegative t in forward mode!",
            "Fixed & checked at 110 digits",
            ERROR_COLOR,
            ERROR_FILL,
            0.0,
            None,
        ),
        (
            "claude",
            "Fable 5.2 (Claude Code, 2x)",
            "Cite Poincar\u00e9 (1882) & Saari (1970);\nclose text-to-Lean gaps",
            "SHA-256 (18,711+9,133) + nanoda",
            QA_COLOR,
            QA_FILL,
            4.35,
            "Credits: M. Barbosa | RAM bypassed via SHA-256",
        ),
    ]

    for idx, (brand, sub, finding, outcome, q_col, q_fill, x_pos, footnote) in enumerate(ref_specs):
        card = make_card(4.18, 2.32, border_color=q_col, fill_color=CARD_BG)
        card.move_to([x_pos, 0.14, 0])

        rb = brand_badge(brand, subtitle=sub, icon_height=0.38, badge_width=3.80)
        if rb.width > 3.82:
            rb.scale_to_fit_width(3.82)
        rb.move_to([x_pos, 0.88, 0])

        q_txt = ui_text(finding, font_size=15, color=q_col, line_spacing=1.15)
        if q_txt.width > 3.82:
            q_txt.scale_to_fit_width(3.82)
        q_txt.move_to([x_pos, 0.04, 0])

        out_pill = make_pill(outcome, color=HUMAN_COLOR, fill_color=HUMAN_FILL, font_size=13)
        if out_pill.width > 3.82:
            out_pill.scale_to_fit_width(3.82)
        out_pill.move_to([x_pos, -0.68, 0])

        arr = m.Arrow(
            author_badge.get_bottom() + m.DOWN * 0.04,
            card.get_top() + m.UP * 0.04,
            color=q_col,
            stroke_width=2.1,
            tip_length=0.14,
            buff=0,
        )

        anims = [
            m.GrowArrow(arr),
            m.FadeIn(card, rb, q_txt, out_pill, shift=m.UP * 0.1),
        ]
        if idx == 0:
            scene.play(m.FadeIn(author_badge, shift=m.DOWN * 0.08), run_time=0.45)
        if footnote:
            fn_txt = ui_text(footnote, font_size=12.5, color=TEXT_MUTED)
            if fn_txt.width > 4.25:
                fn_txt.scale_to_fit_width(4.25)
            fn_txt.move_to([x_pos, -1.16, 0])
            anims.append(m.FadeIn(fn_txt))
        scene.play(*anims, run_time=0.65)
        scene.next_slide()

    # Click 4: Pillar 1 - Internal Logical Soundness
    p1_card = make_card(6.32, 1.96, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    p1_card.move_to([-3.28, -2.50, 0])
    p1_h = ui_text("Pillar 1: Internal Logical Soundness", font_size=17, color=EXEC_COLOR, weight=m.BOLD)
    p1_b = _bullet_list(
        [
            "Lean 4 kernel + standalone Rust nanoda checker",
            "54,812 exported constants | standard axioms only",
            "Mutation tests deliberately rejected false bounds",
        ],
        font_size=14,
        bullet_color=EXEC_COLOR,
        max_width=5.95,
        buff=0.09,
    )
    p1_g = m.VGroup(p1_h, p1_b).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT).move_to(p1_card.get_center())

    scene.play(m.FadeIn(p1_card, p1_g, shift=m.UP * 0.12), run_time=0.65)
    scene.next_slide()

    # Click 5: Pillar 2 - Specification Fidelity
    p2_card = make_card(6.32, 1.96, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    p2_card.move_to([3.28, -2.50, 0])
    p2_h = ui_text("Pillar 2: Specification Fidelity", font_size=17, color=HUMAN_COLOR, weight=m.BOLD)
    p2_b = ui_text(
        "Three rival model families audited Lean theorems\nagainst the genuine physical ODE + 75-115 digit checks:",
        font_size=14,
        color=TEXT_PRIMARY,
    )
    p2_eq = math_tex(r"\ddot{\theta} + a\dot{\theta} + b\sin\theta = 0", font_size=28, color=MATH_YELLOW)
    p2_g = m.VGroup(p2_h, p2_b, p2_eq).arrange(m.DOWN, buff=0.12, aligned_edge=m.LEFT).move_to(p2_card.get_center())

    scene.play(m.FadeIn(p2_card, p2_g, shift=m.UP * 0.12), run_time=0.65)
