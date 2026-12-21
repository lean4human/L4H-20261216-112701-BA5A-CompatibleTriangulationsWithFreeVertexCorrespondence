import Mathlib
import Target

namespace DiagonalSplit

def first : Fin 9 → ℤ × ℤ :=
  ![(0, 0), (20, 0), (20, 20), (0, 20), (11, 5), (16, 1), (14, 5), (5, 3), (9, 3)]

def second : Fin 9 → ℤ × ℤ :=
  ![(0, 0), (20, 0), (20, 20), (0, 20), (2, 15), (19, 17), (8, 7), (14, 18), (10, 19)]

def toReal (p : Fin 9 → ℤ × ℤ) (i : Fin 9) : CTPoint := ((p i).1, (p i).2)

def det (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem cast_det (p : Fin 9 → ℤ × ℤ) (i j k : Fin 9) :
    ctDet (toReal p i) (toReal p j) (toReal p k) = (det (p i) (p j) (p k) : ℝ) := by
  simp [ctDet, toReal, det]

theorem cast_general (p : Fin 9 → ℤ × ℤ)
    (distinct : ∀ i j, i ≠ j → p i ≠ p j)
    (triangles : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → det (p i) (p j) (p k) ≠ 0) :
    ctGeneral (toReal p) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    by_contra hne
    apply distinct i j hne
    apply Prod.ext
    · have coordinate : ((p i).1 : ℝ) = ((p j).1 : ℝ) := congrArg Prod.fst h
      exact_mod_cast coordinate
    · have coordinate : ((p i).2 : ℝ) = ((p j).2 : ℝ) := congrArg Prod.snd h
      exact_mod_cast coordinate
  · intro i j k hij hjk hki
    rw [cast_det]
    exact_mod_cast triangles i j k hij hjk hki

theorem first_general : ctGeneral (toReal first) := by
  apply cast_general
  · decide
  · decide

theorem second_general : ctGeneral (toReal second) := by
  apply cast_general
  · decide
  · decide

def squareCorners (p : Fin 9 → CTPoint) : Prop :=
  p 0 = (0, 0) ∧ p 1 = (20, 0) ∧ p 2 = (20, 20) ∧ p 3 = (0, 20)

theorem boundary_of_square (p : Fin 9 → CTPoint) (corners : squareCorners p)
    (inside : ∀ i, 4 ≤ i.val → 0 < (p i).1 ∧ (p i).1 < 20 ∧ 0 < (p i).2 ∧ (p i).2 < 20) :
    ctBoundary p = {i | i.val < 4} := by
  rcases corners with ⟨c0, c1, c2, c3⟩
  have bounds (i : Fin 9) :
      0 ≤ (p i).1 ∧ (p i).1 ≤ 20 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 20 := by
    by_cases h : 4 ≤ i.val
    · obtain ⟨a, b, c, d⟩ := inside i h
      exact ⟨a.le, b.le, c.le, d.le⟩
    · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        fin_cases i <;> simp_all
      rcases cases with rfl | rfl | rfl | rfl
      all_goals norm_num [c0, c1, c2, c3]
  ext i
  change (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ j, u * (p j).1 + v * (p j).2 ≤ u * (p i).1 + v * (p i).2) ↔ i.val < 4
  constructor
  · rintro ⟨u, v, nz, maximum⟩
    by_contra! hi
    obtain ⟨a, b, c, d⟩ := inside i hi
    rcases le_or_gt 0 u with uh | uh <;> rcases le_or_gt 0 v with vh | vh
    · have bound := maximum 2
      rw [c2] at bound
      rcases nz with u0 | v0
      · nlinarith [mul_pos (lt_of_le_of_ne uh (Ne.symm u0)) (sub_pos.mpr b),
          mul_nonneg vh (sub_nonneg.mpr d.le)]
      · nlinarith [mul_nonneg uh (sub_nonneg.mpr b.le),
          mul_pos (lt_of_le_of_ne vh (Ne.symm v0)) (sub_pos.mpr d)]
    · have bound := maximum 1
      rw [c1] at bound
      nlinarith [mul_nonneg uh (sub_nonneg.mpr b.le), mul_neg_of_neg_of_pos vh c]
    · have bound := maximum 3
      rw [c3] at bound
      nlinarith [mul_neg_of_neg_of_pos uh a, mul_nonneg vh (sub_nonneg.mpr d.le)]
    · have bound := maximum 0
      rw [c0] at bound
      nlinarith [mul_neg_of_neg_of_pos uh a, mul_neg_of_neg_of_pos vh c]
  · intro hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp_all
    rcases cases with rfl | rfl | rfl | rfl
    · refine ⟨-1, -1, by norm_num, fun j => ?_⟩
      rw [c0]
      obtain ⟨a, _, c, _⟩ := bounds j
      norm_num
      linarith
    · refine ⟨1, -1, by norm_num, fun j => ?_⟩
      rw [c1]
      obtain ⟨_, b, c, _⟩ := bounds j
      norm_num
      linarith
    · refine ⟨1, 1, by norm_num, fun j => ?_⟩
      rw [c2]
      obtain ⟨_, b, _, d⟩ := bounds j
      norm_num
      linarith
    · refine ⟨-1, 1, by norm_num, fun j => ?_⟩
      rw [c3]
      obtain ⟨a, _, _, d⟩ := bounds j
      norm_num
      linarith

theorem first_boundary : ctBoundary (toReal first) = {i | i.val < 4} := by
  apply boundary_of_square
  · norm_num [squareCorners, toReal, first]
  · intro i hi
    fin_cases i <;> norm_num [toReal, first] at hi <;> norm_num [toReal, first]

theorem second_boundary : ctBoundary (toReal second) = {i | i.val < 4} := by
  apply boundary_of_square
  · norm_num [squareCorners, toReal, second]
  · intro i hi
    fin_cases i <;> norm_num [toReal, second] at hi <;> norm_num [toReal, second]

def diagonal (i j : Fin 9) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

instance (i j : Fin 9) : Decidable (diagonal i j) := by
  unfold diagonal
  infer_instance

def sideCount (p : Fin 9 → ℤ × ℤ) (i j : Fin 9) : ℕ :=
  (Finset.univ.filter (fun k => 4 ≤ k.val ∧ 0 < det (p i) (p j) (p k))).card

theorem first_sides (i j : Fin 9) (ij : diagonal i j) :
    sideCount first i j = 0 ∨ sideCount first i j = 5 := by
  have check : ∀ i j : Fin 9, diagonal i j →
      sideCount first i j = 0 ∨ sideCount first i j = 5 := by decide
  exact check i j ij

theorem second_sides (i j : Fin 9) (ij : diagonal i j) :
    sideCount second i j = 2 ∨ sideCount second i j = 3 := by
  have check : ∀ i j : Fin 9, diagonal i j →
      sideCount second i j = 2 ∨ sideCount second i j = 3 := by decide
  exact check i j ij

theorem no_matching_hull_diagonal (i j a b : Fin 9)
    (ij : diagonal i j) (ab : diagonal a b) :
    sideCount first i j ≠ sideCount second a b := by
  have hp := first_sides i j ij
  have hq := second_sides a b ab
  omega

noncomputable def realSideCount (p : Fin 9 → CTPoint) (i j : Fin 9) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k => k ∉ ctBoundary p ∧ 0 < ctDet (p i) (p j) (p k))).card

theorem real_side_count (p : Fin 9 → ℤ × ℤ)
    (boundary : ctBoundary (toReal p) = {i | i.val < 4}) (i j : Fin 9) :
    realSideCount (toReal p) i j = sideCount p i j := by
  classical
  unfold realSideCount sideCount
  congr 1
  ext k
  simp [boundary, cast_det]

theorem diagonal_separator_obstruction :
    ∃ p q : Fin 9 → CTPoint,
      ctGeneral p ∧ ctGeneral q ∧
      ctBoundary p = {i | i.val < 4} ∧ ctBoundary q = {i | i.val < 4} ∧
      (ctBoundary p).ncard = (ctBoundary q).ncard ∧
      ∀ i j a b, diagonal i j → diagonal a b → realSideCount p i j ≠ realSideCount q a b := by
  refine ⟨toReal first, toReal second, first_general, second_general, first_boundary, second_boundary, ?_, ?_⟩
  · rw [first_boundary, second_boundary]
  · intro i j a b dij dab
    rw [real_side_count first first_boundary, real_side_count second second_boundary]
    exact no_matching_hull_diagonal i j a b dij dab

end DiagonalSplit

#print axioms DiagonalSplit.first_general
#print axioms DiagonalSplit.second_general
#print axioms DiagonalSplit.first_boundary
#print axioms DiagonalSplit.second_boundary
#print axioms DiagonalSplit.no_matching_hull_diagonal

#print axioms DiagonalSplit.diagonal_separator_obstruction
