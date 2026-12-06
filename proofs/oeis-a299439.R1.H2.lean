
-- re-trigger check-proofimport OMAReductions.R_oeis_a299439_R1
import Mathlib

-- Step oeis-a299439.R1.H2 -- DISPROOF
-- Credit: @Sakura-Tear-deepsleep
-- H2 := forall k in {k : Nat | Represents k 4354}, 4354 <= k
-- FALSE: 4352 ones with 4 and 1452 (4354 entries) have sum 4352+4+1452 = 5808
-- and product 4*1452 = 5808; so Represents 1452 4354 holds while 1452 < 4354.

namespace OMA.S_oeis_a299439

private def f (x : Nat) : Nat := if x < 4352 then 1 else if x = 4352 then 4 else 1452

private def witness (j : Fin 4354) : Nat := f j.val

private lemma witness_bound (j : Fin 4354) : 1 <= witness j ∧ witness j <= 1452 := by
  unfold witness f
  split_ifs <;> omega

private lemma f_le (x : Nat) : 1 <= f x ∧ f x <= 1452 := by
  unfold f; split_ifs <;> omega

private lemma prod_eq : (∏ j : Fin 4354, witness j) = 5808 := by
  unfold witness
  rw [Fin.prod_univ_eq_prod_range f 4354]
  -- split range 4354 = range 4352 plus the two last
  rw [show (4354 : Nat) = 4352 + 2 from rfl]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have h1 : (∏ x ∈ Finset.range 4352, f x) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    unfold f
    have : x < 4352 := Finset.mem_range.mp hx
    simp [this]
  rw [h1]
  unfold f
  norm_num

private lemma sum_eq : (∑ j : Fin 4354, witness j) = 5808 := by
  unfold witness
  rw [Fin.sum_univ_eq_sum_range f 4354]
  rw [show (4354 : Nat) = 4352 + 2 from rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : (∑ x ∈ Finset.range 4352, f x) = 4352 := by
    have : ∀ x ∈ Finset.range 4352, f x = 1 := by
      intro x hx
      unfold f
      have : x < 4352 := Finset.mem_range.mp hx
      simp [this]
    rw [Finset.sum_congr rfl this]
    simp
  rw [h1]
  unfold f
  norm_num

private lemma represents_1452 : Represents 1452 4354 :=
  ⟨witness, witness_bound, by rw [prod_eq, sum_eq]⟩

end OMA.S_oeis_a299439

theorem OMA.disproof : ¬ (OMA.R_oeis_a299439_R1.H2) := by
  intro h2
  have hmem : (1452 : Nat) ∈ {k : Nat | OMA.S_oeis_a299439.Represents k 4354} :=
    OMA.S_oeis_a299439.represents_1452
  have h := h2 1452 hmem
  omega
