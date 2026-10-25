from pathlib import Path
import math
import itertools
import shutil
import subprocess
import xml.etree.ElementTree as ET

import numpy as np
from PIL import Image, ImageOps
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


ROOT = Path(__file__).resolve().parent
PDF_ROOT = ROOT / "output" / "pdf"
INK = "#182D40"
MUTED = "#526578"
RULE = "#D8E1E7"
TEAL = "#007E87"
GOLD = "#AE6C0D"
BLUE = "#466B99"
PALE_TEAL = "#E8F5F4"
PALE_GOLD = "#FCF2DF"
PALE_BLUE = "#EDF1F7"
WHITE = "#FFFFFF"
FONT_ROOT = Path("/System/Library/Fonts/Supplemental")
pdfmetrics.registerFont(TTFont("FigureArial", str(FONT_ROOT / "Arial.ttf")))
pdfmetrics.registerFont(TTFont("FigureArialBold", str(FONT_ROOT / "Arial Bold.ttf")))


class Drawing:
    def __init__(self, name, title, height):
        self.name = name
        self.title = title
        self.width = 1000
        self.height = height
        self.items = []

    def text(self, horizontal, vertical, value, size=19, color=INK, bold=False, anchor="start"):
        self.items.append(("text", horizontal, vertical, value, size, color, bold, anchor))

    def path(self, points, color=INK, width=2, fill=None, closed=False, dash=False, opacity=1):
        self.items.append(("path", list(points), color, width, fill, closed, dash, opacity))

    def line(self, start, end, color=RULE, width=1.5, dash=False):
        self.path([start, end], color, width, dash=dash)

    def rectangle(self, horizontal, vertical, width, height, fill=WHITE, stroke=RULE):
        self.path([(horizontal, vertical), (horizontal + width, vertical),
                   (horizontal + width, vertical + height), (horizontal, vertical + height)],
                  stroke, 1, fill, True)

    def ellipse(self, horizontal, vertical, radius_x, radius_y, color=INK, width=2, fill=None, dash=False):
        angles = np.linspace(0, 2 * math.pi, 121)
        points = [(horizontal + radius_x * math.cos(angle),
                   vertical + radius_y * math.sin(angle)) for angle in angles]
        self.path(points, color, width, fill, True, dash)

    def arrow(self, start, end, color=TEAL, width=2, dash=False, head=9):
        self.line(start, end, color, width, dash)
        delta = np.array(end, dtype=float) - np.array(start, dtype=float)
        delta /= np.linalg.norm(delta)
        normal = np.array([-delta[1], delta[0]])
        tip = np.array(end)
        self.path([tip - head * delta + head * .45 * normal, tip,
                   tip - head * delta - head * .45 * normal], color, width)

    def heading(self, subtitle, status):
        self.text(42, 43, self.title, 28, bold=True)
        self.text(42, 73, subtitle, 18, MUTED)
        self.line((42, 91), (958, 91))
        self.text(958, self.height - 20, status, 15, MUTED, anchor="end")

    def save(self):
        PDF_ROOT.mkdir(parents=True, exist_ok=True)
        svg = ET.Element("svg", xmlns="http://www.w3.org/2000/svg",
                         width=str(self.width), height=str(self.height),
                         viewBox=f"0 0 {self.width} {self.height}", role="img")
        ET.SubElement(svg, "title").text = self.title
        ET.SubElement(svg, "desc").text = "Scientific figure for the Turok correspondence; see the adjacent letter caption for assumptions."
        ET.SubElement(svg, "rect", width="100%", height="100%", fill=WHITE)
        output = canvas.Canvas(str(PDF_ROOT / f"{self.name}.pdf"), pagesize=(self.width, self.height))
        output.setTitle(self.title)
        output.setAuthor("Tom Blackburn")
        for item in self.items:
            output.saveState()
            if item[0] == "text":
                _, horizontal, vertical, value, size, color, bold, anchor = item
                font = "FigureArialBold" if bold else "FigureArial"
                attributes = {"x": str(horizontal), "y": str(vertical), "fill": color,
                              "font-family": "Arial, sans-serif", "font-size": str(size),
                              "font-weight": "700" if bold else "400", "text-anchor": anchor}
                ET.SubElement(svg, "text", attributes).text = value
                output.setFont(font, size)
                output.setFillColor(color)
                if anchor == "middle":
                    output.drawCentredString(horizontal, self.height - vertical, value)
                elif anchor == "end":
                    output.drawRightString(horizontal, self.height - vertical, value)
                else:
                    output.drawString(horizontal, self.height - vertical, value)
                text_width = pdfmetrics.stringWidth(value, font, size)
                left = horizontal if anchor == "start" else horizontal - text_width / (2 if anchor == "middle" else 1)
                assert left >= 5 and left + text_width <= self.width - 5, (self.name, value)
            else:
                _, points, color, width, fill, closed, dash, opacity = item
                attributes = {"points": " ".join(f"{horizontal:.3f},{vertical:.3f}" for horizontal, vertical in points),
                              "stroke": color, "stroke-width": str(width), "fill": fill or "none",
                              "stroke-linejoin": "round", "stroke-linecap": "round", "opacity": str(opacity)}
                if dash:
                    attributes["stroke-dasharray"] = "7 6"
                    output.setDash(7, 6)
                ET.SubElement(svg, "polygon" if closed else "polyline", attributes)
                output.setStrokeColor(color)
                output.setLineWidth(width)
                output.setLineJoin(1)
                output.setStrokeAlpha(opacity)
                output.setFillAlpha(opacity)
                if fill:
                    output.setFillColor(fill)
                pdf_path = output.beginPath()
                pdf_path.moveTo(points[0][0], self.height - points[0][1])
                for horizontal, vertical in points[1:]:
                    pdf_path.lineTo(horizontal, self.height - vertical)
                if closed:
                    pdf_path.close()
                output.drawPath(pdf_path, stroke=1, fill=int(fill is not None))
            output.restoreState()
        output.showPage()
        output.save()
        ET.indent(svg)
        ET.ElementTree(svg).write(ROOT / f"{self.name}.svg", encoding="utf-8", xml_declaration=True)
        subprocess.run([shutil.which("pdftoppm"), "-scale-to", "1800", "-singlefile", "-png",
                        str(PDF_ROOT / f"{self.name}.pdf"), str(ROOT / self.name)], check=True)


def prism(drawing, horizontal, vertical, scale=1, accented=False):
    front = [(horizontal, vertical - 21 * scale), (horizontal + 18 * scale, vertical - 10 * scale),
             (horizontal + 18 * scale, vertical + 12 * scale), (horizontal, vertical + 23 * scale),
             (horizontal - 18 * scale, vertical + 12 * scale), (horizontal - 18 * scale, vertical - 10 * scale)]
    drawing.path(front, GOLD if accented else BLUE, 1.5, PALE_GOLD if accented else PALE_BLUE, True)
    drawing.line((horizontal, vertical - 21 * scale), (horizontal, vertical + 23 * scale), RULE, 1)
    drawing.line((horizontal - 18 * scale, vertical - 10 * scale), (horizontal + 18 * scale, vertical + 12 * scale), RULE, 1)


def physical_picture():
    drawing = Drawing("figure_01_phase_closure", "Propagation, self-closure and a retained twist", 710)
    drawing.heading("A physical proposal above; the finite braid result below.", "SCHEMATIC  |  No particle geometry, spin or mass is derived by this drawing")
    drawing.text(48, 130, "A   Propagation", 23, TEAL, True)
    drawing.text(550, 130, "B   Proposed self-closure", 23, GOLD, True)
    drawing.line((500, 117), (500, 407))
    for horizontal in [98, 178, 258, 338, 418]:
        prism(drawing, horizontal, 239, 1.3)
    for offset, color in [(-11, TEAL), (0, BLUE), (11, GOLD)]:
        points = [(horizontal, 239 + offset + 12 * math.sin((horizontal - 60) * math.pi / 160))
                  for horizontal in np.linspace(60, 451, 180)]
        drawing.path(points, WHITE, 7)
        drawing.path(points, color, 3)
        drawing.arrow(points[-3], points[-1], color, 3, head=8)
    drawing.text(255, 354, "Balanced passage through prism cells", 19, anchor="middle")
    drawing.text(255, 388, "No closure defect retained", 17, MUTED, anchor="middle")
    for horizontal in [583, 668, 838, 923]:
        prism(drawing, horizontal, 268, 1.1)
    angles = np.linspace(-math.pi / 2, 3 * math.pi / 2, 241)
    loop = [(751 + 128 * math.cos(angle), 236 + 65 * math.sin(angle)) for angle in angles]
    drawing.path(loop, WHITE, 13)
    drawing.path(loop, GOLD, 4)
    drawing.arrow(loop[45], loop[49], GOLD, 4, head=11)
    drawing.arrow(loop[165], loop[169], GOLD, 4, head=11)
    prism(drawing, 751, 301, 1.2, accented=True)
    drawing.text(751, 232, "Excitation", 19, GOLD, anchor="middle")
    drawing.text(751, 257, "returns to itself", 17, GOLD, anchor="middle")
    drawing.text(751, 354, "Defect / retained internal imbalance", 19, anchor="middle")
    drawing.text(751, 388, "The loop is not the Kerr constituent", 17, MUTED, anchor="middle")
    drawing.rectangle(42, 424, 916, 221, PALE_BLUE, PALE_BLUE)
    drawing.text(62, 459, "C   Strand return does not imply untwisting", 22, bold=True)
    drawing.text(62, 499, "Exact braid example", 18, MUTED)
    drawing.text(62, 538, "(σ1 σ2)³ = Δ² ≠ 1", 25, bold=True)
    drawing.text(62, 577, "Same endpoint order;", 17, MUTED)
    drawing.text(62, 601, "nontrivial central twist.", 17, MUTED)
    braid_slots = [0, 1, 2]
    colors = [TEAL, BLUE, GOLD]
    lanes = [511, 546, 581]
    for crossing, upper_slot in enumerate([0, 1, 0, 1, 0, 1]):
        lower_slot = upper_slot + 1
        left = 370 + crossing * 85
        curves = {}
        for slot in range(3):
            target = lower_slot if slot == upper_slot else upper_slot if slot == lower_slot else slot
            curves[slot] = [(left + 85 * fraction,
                             lanes[slot] + (lanes[target] - lanes[slot]) * (1 - math.cos(math.pi * fraction)) / 2)
                            for fraction in np.linspace(0, 1, 61)]
        for slot in [slot for slot in range(3) if slot != upper_slot] + [upper_slot]:
            if slot == upper_slot:
                drawing.path(curves[slot], WHITE, 9)
            drawing.path(curves[slot], colors[braid_slots[slot]], 3.5)
        braid_slots[upper_slot], braid_slots[lower_slot] = braid_slots[lower_slot], braid_slots[upper_slot]
        drawing.text(left + 42.5, 620, "σ1" if upper_slot == 0 else "σ2", 17, MUTED, anchor="middle")
    assert braid_slots == [0, 1, 2]
    for slot, color in enumerate(colors):
        for horizontal in [370, 880]:
            drawing.ellipse(horizontal, lanes[slot], 5, 5, color, 1, color)
    drawing.text(500, 672, "Internal-channel colours are labels, not an assertion of QCD charge.", 17, MUTED, anchor="middle")
    drawing.save()


def state_decompositions():
    drawing = Drawing("figure_02_state_decompositions", "One state space, three different decompositions", 630)
    drawing.heading("Level 167: each aligned column below represents one eigenline, not one spatial cell.", "EXACT FINITE COUNTS  |  Negative J does not mean negative probability or negative H energy")
    for horizontal, label, color in [(48, "Constant mode", TEAL), (315, "Golden pair", GOLD), (585, "Complementary sector", BLUE)]:
        drawing.rectangle(horizontal, 119, 17, 17, color, color)
        drawing.text(horizontal + 27, 135, label, 19, bold=True)
    start = 256
    step = 40
    colors = [TEAL] + [GOLD] * 2 + [BLUE] * 12
    sheet = [1, -1, -1] + [1] * 12
    metric = [1, 1, -1] + [1] * 6 + [-1] * 6
    assert sum(value == 1 for value in sheet) == 13
    assert sum(value == 1 for value in metric) == 8
    assert [[sum(sheet[index] == sheet_sign and metric[index] == metric_sign for index in range(15))
             for sheet_sign in [1, -1]] for metric_sign in [1, -1]] == [[7, 1], [6, 1]]
    drawing.text(48, 183, "Spectral dimensions", 18, bold=True)
    for first, count in [(0, 1), (1, 2), (3, 12)]:
        left = start + step * first
        right = left + step * count - 5
        drawing.line((left, 192), (right, 192), INK, 1)
        drawing.text((left + right) / 2, 180, str(count), 19, bold=True, anchor="middle")
    drawing.text(940, 183, "15", 20, bold=True, anchor="end")
    for index, color in enumerate(colors):
        horizontal = start + index * step
        drawing.rectangle(horizontal, 205, 35, 34, color, color)
        drawing.text(horizontal + 17.5, 229, "•", 22, WHITE, anchor="middle")
    drawing.text(48, 229, "Eigenlines of B", 18)
    for vertical, label, values, total in [(278, "Sheet parity U", sheet, "13 / 2"),
                                          (332, "Metric sign J", metric, "8 / 7")]:
        drawing.text(48, vertical, label, 19, bold=True)
        for index, sign in enumerate(values):
            horizontal = start + index * step
            drawing.rectangle(horizontal, vertical - 26, 35, 36,
                              WHITE if sign > 0 else PALE_BLUE)
            drawing.text(horizontal + 17.5, vertical, "+" if sign > 0 else "−", 23, anchor="middle")
        drawing.text(950, vertical, total, 18, bold=True, anchor="end")
    drawing.text(940, 368, "positive / negative", 15, MUTED, anchor="end")
    drawing.line((42, 390), (958, 390))
    drawing.text(48, 427, "Joint multiplicities", 21, bold=True)
    drawing.text(236, 461, "U = +1", 17, anchor="middle")
    drawing.text(353, 461, "U = −1", 17, anchor="middle")
    for vertical, label, values in [(499, "J = +1", [7, 1]), (545, "J = −1", [6, 1])]:
        drawing.text(48, vertical, label, 18)
        for horizontal, value in zip([236, 353], values):
            drawing.rectangle(horizontal - 48, vertical - 27, 96, 39, PALE_BLUE)
            drawing.text(horizontal, vertical, str(value), 22, bold=True, anchor="middle")
    drawing.text(480, 435, "The two golden lines are both U-odd", 20, bold=True)
    drawing.text(480, 466, "but have opposite metric signs.", 20, bold=True)
    drawing.text(480, 509, "Galois conjugation exchanges the golden values.", 18, MUTED)
    drawing.text(480, 539, "U changes the sign of both eigenvectors.", 18, MUTED)
    drawing.text(480, 569, "These are not the same operation.", 18, MUTED)
    drawing.save()


RIGHT = np.array([1, -1, 0]) / math.sqrt(2)
NORMAL = np.array([1, 1, 1]) / math.sqrt(3)
IN_PLANE = np.array([1, 1, -2]) / math.sqrt(6)
UP = .65 * NORMAL + math.sqrt(1 - .65 ** 2) * IN_PLANE
DEPTH = np.cross(RIGHT, UP)
GEOMETRY_SCALE = 80


def tetrahedron(drawing, sites, horizontal, vertical, flat=False, reference_center=None):
    centre = np.array([.45, .45, .45]) if reference_center is None else reference_center
    points = [(horizontal + GEOMETRY_SCALE * np.dot(point - centre, RIGHT),
               vertical - GEOMETRY_SCALE * np.dot(point - centre, UP)) for point in sites]
    faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    faces.sort(key=lambda face: np.dot(np.mean(sites[list(face)], axis=0), DEPTH))
    for face in faces:
        if flat and 0 in face:
            continue
        drawing.path([points[index] for index in face], RULE, .8, PALE_TEAL, True, opacity=.65)
    for first, second in [(1, 2), (2, 3), (3, 1)]:
        drawing.line(points[first], points[second], TEAL, 2.5)
    for second in [1, 2, 3]:
        drawing.line(points[0], points[second], GOLD, 2)
    for index, point in enumerate(points):
        drawing.ellipse(*point, 4.5, 4.5, GOLD if index == 0 else TEAL, 1,
                        GOLD if index == 0 else TEAL)


def cell_vertices(parameter):
    return np.array([np.roll([first, second * parameter, 0], shift)
                     for shift in range(3) for first, second in itertools.product([-1, 1], repeat=2)])


def cell_geometry(drawing, parameter, horizontal, vertical):
    sites = cell_vertices(parameter)
    reference = cell_vertices(1)
    edges = [(first, second) for first, second in itertools.combinations(range(12), 2)
             if np.isclose(np.sum((reference[first] - reference[second]) ** 2), 2)]
    assert len(edges) == 24
    assert all(np.isclose(np.sum((sites[first] - sites[second]) ** 2),
                          2 * (parameter ** 2 - parameter + 1)) for first, second in edges)
    unique = np.unique(sites, axis=0)
    assert len(unique) == (6 if parameter == 0 else 12)
    assert np.linalg.matrix_rank(unique) == 3
    points = [(horizontal + GEOMETRY_SCALE * np.dot(point, RIGHT),
               vertical - GEOMETRY_SCALE * np.dot(point, UP)) for point in sites]
    hull_faces = set()
    for triple in itertools.combinations(range(len(unique)), 3):
        first, second, third = unique[list(triple)]
        normal = np.cross(second - first, third - first)
        if np.linalg.norm(normal) < 1e-9:
            continue
        distances = (unique - first) @ normal
        if np.all(distances <= 1e-9) or np.all(distances >= -1e-9):
            hull_faces.add(tuple(np.flatnonzero(np.abs(distances) < 1e-9)))
    assert len(hull_faces) == (8 if parameter == 0 else 14 if parameter == 1 else 20)
    for face_indices in sorted(hull_faces, key=lambda indices: np.mean(unique[list(indices)], axis=0) @ DEPTH):
        face_sites = unique[list(face_indices)]
        centre = np.mean(face_sites, axis=0)
        axis = face_sites[0] - centre
        axis /= np.linalg.norm(axis)
        normal = np.cross(face_sites[1] - face_sites[0], face_sites[2] - face_sites[0])
        normal = normal / np.linalg.norm(normal)
        other_axis = np.cross(normal, axis)
        ordered = sorted(face_sites, key=lambda point: math.atan2((point - centre) @ other_axis, (point - centre) @ axis))
        projected = [(horizontal + GEOMETRY_SCALE * (point @ RIGHT),
                      vertical - GEOMETRY_SCALE * (point @ UP)) for point in ordered]
        drawing.path(projected, RULE, .5, PALE_BLUE, True, opacity=.3)
    for first, second in edges:
        drawing.line(points[first], points[second], "#A8B8C4", 1.1)
    if 0 < parameter < 1:
        nearest = min(np.sum((sites[first] - sites[second]) ** 2)
                      for first, second in itertools.combinations(range(12), 2))
        hull_edges = [(first, second) for first, second in itertools.combinations(range(12), 2)
                      if np.isclose(np.sum((sites[first] - sites[second]) ** 2), nearest)]
        assert len(hull_edges) == 30
        additional = set(hull_edges) - set(edges)
        assert len(additional) == 6
        for first, second in additional:
            drawing.line(points[first], points[second], BLUE, 1.5, dash=True)
    else:
        geometric_edges = {tuple(sorted((tuple(sites[first]), tuple(sites[second]))))
                           for first, second in edges}
        assert len(geometric_edges) == (12 if parameter == 0 else 24)
    for point in points:
        drawing.ellipse(*point, 3, 3, MUTED, 1, WHITE)
    face = np.array([[1, parameter, 0], [parameter, 0, 1], [0, 1, parameter]])
    assert all(any(np.array_equal(vertex, candidate) for candidate in sites) for vertex in face)
    selected = [(horizontal + GEOMETRY_SCALE * np.dot(point, RIGHT),
                 vertical - GEOMETRY_SCALE * np.dot(point, UP)) for point in face]
    drawing.path(selected, TEAL, 2.5, PALE_TEAL, True, opacity=.8)
    for point in selected:
        drawing.line((horizontal, vertical), point, GOLD, 2.5)
        drawing.ellipse(*point, 4, 4, TEAL, 1, TEAL)
    drawing.ellipse(horizontal, vertical, 4, 4, GOLD, 1, GOLD)
    volume = abs(np.linalg.det(face)) / 6
    assert np.isclose(volume, (1 + parameter ** 3) / 6)
    assert volume >= 1 / 6 - 1e-12


def unfolding_faces(fraction):
    base = np.array([[1., 1., 0.], [1., 0., 1.], [0., 1., 1.]])
    result = [base]
    for first_index, second_index, opposite_index in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        first, second, opposite = base[[first_index, second_index, opposite_index]]
        axis = second - first
        axis /= np.linalg.norm(axis)
        target = first + second - opposite
        initial = -first
        radial = initial - np.dot(initial, axis) * axis
        target_radial = target - first - np.dot(target - first, axis) * axis
        angle = math.atan2(np.dot(axis, np.cross(radial, target_radial)), np.dot(radial, target_radial))
        angle *= fraction
        rotated = (initial * math.cos(angle) + np.cross(axis, initial) * math.sin(angle)
                   + axis * np.dot(axis, initial) * (1 - math.cos(angle)))
        apex = first + rotated
        triangle = np.array([first, second, apex])
        assert all(np.isclose(np.sum((triangle[left] - triangle[right]) ** 2), 2)
                   for left, right in itertools.combinations(range(3), 2))
        if fraction == 0:
            assert np.allclose(apex, 0)
        if fraction == 1:
            assert np.allclose(apex, target) and np.isclose(sum(apex), 2)
        result.append(triangle)
    return result


def draw_unfolding(drawing, fraction, horizontal, vertical):
    triangles = unfolding_faces(fraction)
    centre = np.array([2 / 3] * 3)
    ordered = sorted(enumerate(triangles), key=lambda item: np.mean(item[1], axis=0) @ DEPTH)
    for index, triangle in ordered:
        points = [(horizontal + GEOMETRY_SCALE * ((point - centre) @ RIGHT),
                   vertical - GEOMETRY_SCALE * ((point - centre) @ UP)) for point in triangle]
        drawing.path(points, TEAL if index == 0 else GOLD, 2,
                     PALE_TEAL if index == 0 else PALE_GOLD, True, opacity=.8)
    for triangle in triangles[1:]:
        points = [(horizontal + GEOMETRY_SCALE * ((point - centre) @ RIGHT),
                   vertical - GEOMETRY_SCALE * ((point - centre) @ UP)) for point in triangle]
        drawing.line(points[0], points[1], TEAL, 2.5)
        drawing.ellipse(*points[2], 4, 4, GOLD, 1, GOLD)


def deformation_geometry():
    drawing = Drawing("figure_03_compression_and_sheet", "Unfolding and two planar limits", 1130)
    drawing.heading("Three different constructions, shown from the same view and at the same scale.",
                    "GEOMETRY, NOT A DERIVED SPACETIME TRANSITION  |  See the caption for scope")
    drawing.text(48, 130, "A   Unfold the faces", 23, bold=True)
    drawing.text(48, 160, "Cut three apex edges; hinge the rigid faces outward around the teal base.", 18, MUTED)
    net = unfolding_faces(1)
    assert len(np.unique(np.round(np.vstack(net), 10), axis=0)) == 6
    for first, second in itertools.combinations(net, 2):
        separating_axes = [np.cross(NORMAL, triangle[(index + 1) % 3] - triangle[index])
                           for triangle in [first, second] for index in range(3)]
        assert any(np.max(first @ axis) <= np.min(second @ axis) + 1e-9
                   or np.max(second @ axis) <= np.min(first @ axis) + 1e-9
                   for axis in separating_axes)
    for horizontal, fraction, label in [(185, 0, "Closed tetrahedron"), (500, .5, "Halfway open"), (815, 1, "Four-triangle net")]:
        draw_unfolding(drawing, fraction, horizontal, 245)
        drawing.text(horizontal, 400, label, 20, bold=True, anchor="middle")
    drawing.arrow((330, 245), (365, 245), MUTED)
    drawing.arrow((645, 245), (680, 245), MUTED)
    drawing.text(500, 433, "Face shapes and edge lengths are preserved; the cut apex has three copies.", 18, MUTED, anchor="middle")
    drawing.line((42, 453), (958, 453))
    drawing.text(48, 490, "B   Continue the existing labelled coordinates", 23, bold=True)
    drawing.text(48, 520, "r = (1,t,0), (t,0,1), (0,1,t), plus the origin. This is not a rigid-face unfolding.", 18, MUTED)
    for horizontal, parameter, volume in [(185, 1, "1/3"), (500, 0, "1/6"), (815, -1, "0")]:
        face = np.array([[1, parameter, 0], [parameter, 0, 1], [0, 1, parameter]], dtype=float)
        sites = np.vstack([np.zeros(3), face])
        assert np.isclose(abs(np.linalg.det(face)) / 6, abs(1 + parameter ** 3) / 6)
        assert np.linalg.matrix_rank(face) == (2 if parameter == -1 else 3)
        if parameter == -1:
            assert np.allclose(face.sum(axis=0), 0)
            assert np.allclose(np.linalg.eigvalsh(face @ face.T), [0, 3, 3])
            assert np.linalg.matrix_rank(cell_vertices(parameter)) == 3
            roots = np.vstack([face, -face])
            assert len(np.unique(roots, axis=0)) == 6
            assert np.allclose(np.sum(roots ** 2, axis=1), 2)
        tetrahedron(drawing, sites, horizontal, 626, flat=parameter == -1,
                    reference_center=np.mean(sites, axis=0))
        drawing.text(horizontal, 724, f"t = {parameter:g}    V = {volume}", 20, bold=True, anchor="middle")
    drawing.arrow((330, 626), (365, 626), MUTED)
    drawing.arrow((645, 626), (680, 626), MUTED, dash=True)
    drawing.text(500, 757, "At t = −1: planar matter triangle; ±r give A2. The full cell remains three-dimensional.", 17, MUTED, anchor="middle")
    drawing.line((42, 777), (958, 777))
    drawing.text(48, 814, "C   Flatten by an independent height coordinate", 23, bold=True)
    drawing.text(48, 844, "Restart at t = 1. Keep the face fixed and move the fourth vertex into its plane.", 18, MUTED)
    face = np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1]], dtype=float)
    centroid = np.mean(face, axis=0)
    for horizontal, parameter, volume in [(185, 1, "1/3"), (500, .5, "1/6"), (815, 0, "0")]:
        sites = np.vstack([(1 - parameter) * centroid, face])
        coframe = sites[1:] - sites[0]
        assert np.isclose(np.linalg.det(coframe), -2 * parameter)
        assert np.linalg.matrix_rank(coframe) == (2 if parameter == 0 else 3)
        tetrahedron(drawing, sites, horizontal, 940, flat=parameter == 0)
        drawing.text(horizontal, 1029, f"s = {parameter:g}    V = {volume}", 20, bold=True, anchor="middle")
    drawing.arrow((330, 940), (365, 940), MUTED)
    drawing.arrow((645, 940), (680, 940), MUTED)
    drawing.text(500, 1062, "V(s) = |s|/3. The connecting edges change length; no faces are unfolded.", 18, MUTED, anchor="middle")
    drawing.save()


def overview():
    filenames = ["figure_01_phase_closure", "figure_02_state_decompositions",
                 "figure_03_brandt_boundaries", "figure_03_compression_and_sheet"]
    panels = []
    for name in filenames:
        picture = Image.open(ROOT / f"{name}.png").convert("RGB")
        picture = picture.resize((1000, round(picture.height * 1000 / picture.width)), Image.Resampling.LANCZOS)
        panels.append(ImageOps.expand(picture, border=1, fill=RULE))
    total = Image.new("RGB", (1042, sum(picture.height for picture in panels) + 80), "#EDF1F4")
    vertical = 20
    for picture in panels:
        total.paste(picture, (20, vertical))
        vertical += picture.height + 20
    total.save(ROOT / "figure_overview.png")


if __name__ == "__main__":
    physical_picture()
    state_decompositions()
    deformation_geometry()
    from build_brandt_figure import build
    build()
    overview()
    print("Created four vector SVGs, four vector PDFs, PDF-rendered PNGs and an overview.")
    print("Checked state multiplicities, Brandt boundary covariances and the displayed unfolding/sheet geometry.")
