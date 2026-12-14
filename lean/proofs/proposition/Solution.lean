import Target
import Collatz32

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hw
  have hn : 4 ≤ (32 : ℕ) := by omega
  have ht : 1 ≤ (3 : ℕ) := by omega
  have hbound : 2 ^ (3 + 2) ≤ (32 : ℕ) := by norm_num
  obtain ⟨h, hOne, hFirst, index, hMono, _, _, d, hDegrees⟩ :=
    hw 32 hn 3 ht hbound
  have hOne' : Collatz32.testSeq h = 1 := hOne
  have hFirst' : ∀ i : ℕ, i < h → Collatz32.testSeq i ≠ 1 := hFirst
  have hDegrees' : ∀ j : Fin 8,
      index j ≤ h ∧ (Collatz32.testSeq (index j)).natDegree = d := hDegrees
  have h8 : h ≤ 8 := by
    by_contra hgt
    exact hFirst' 8 (by omega) Collatz32.seq8
  have h01 : index (0 : Fin 8) < index 1 := hMono (by decide)
  have h12 : index (1 : Fin 8) < index 2 := hMono (by decide)
  have h23 : index (2 : Fin 8) < index 3 := hMono (by decide)
  have h34 : index (3 : Fin 8) < index 4 := hMono (by decide)
  have h45 : index (4 : Fin 8) < index 5 := hMono (by decide)
  have h56 : index (5 : Fin 8) < index 6 := hMono (by decide)
  have h67 : index (6 : Fin 8) < index 7 := hMono (by decide)
  have hlast : index (7 : Fin 8) ≤ h := (hDegrees' 7).1
  have hleft : index (0 : Fin 8) = 0 ∨ index 0 = 1 := by omega
  have hright : index (7 : Fin 8) = 7 ∨ index 7 = 8 := by omega
  have hdleft := (hDegrees' 0).2
  have hdright := (hDegrees' 7).2
  rcases hleft with hleft | hleft <;> rcases hright with hright | hright
  all_goals rw [hleft] at hdleft
  all_goals rw [hright] at hdright
  all_goals simp only [Collatz32.degree0, Collatz32.degree1] at hdleft
  all_goals simp only [Collatz32.degree7, Collatz32.degree8] at hdright
  all_goals omega
