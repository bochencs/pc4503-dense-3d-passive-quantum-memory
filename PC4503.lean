import Mathlib.Tactic

/-!
Finite lemmas for the packing and perturbed syndrome estimates.
The continuum estimates and quantum dynamics are proved in PROOF.md.
-/

open Finset
open scoped BigOperators

namespace DenseMemory

theorem childCount :
    let b : ℕ := 54 * 10^23
    (10000 * (4002*b)^2)^2 < b^5 := by decide

theorem scaleMargins :
    (9/10 : ℚ) / (19/20) = 18/19 ∧
    (18/19 : ℚ) < 1 - 1/50 ∧
    3*(9/10 : ℚ) - 2/50 - (51/50)*(5/2) = 11/100 ∧
    (1/50 : ℚ) * (20/19 - 1) = 1/950 := by norm_num

variable {α : Type*} [DecidableEq α]

def toggle (W s : Finset α) := (s \ W) ∪ (W \ s)

theorem toggle_twice (W s : Finset α) : toggle W (toggle W s) = s := by
  ext x
  simp only [toggle, mem_union, mem_sdiff]
  tauto

theorem toggle_distance (W s : Finset α) : toggle s (toggle W s) = W := by
  ext x
  simp only [toggle, mem_union, mem_sdiff]
  tauto

theorem drop_bound {W s : Finset α} (h : 3 * W.card ≤ 4 * (s ∩ W).card) :
    2 * (toggle W s).card + W.card ≤ 2 * s.card := by
  have hd : Disjoint (s \ W) (W \ s) := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hs := card_sdiff_add_card_inter s W
  have hw := card_sdiff_add_card_inter W s
  rw [inter_comm W s] at hw
  rw [toggle, card_union_of_disjoint hd]
  omega

theorem below_margin {W s u : Finset α}
    (hs : 4 * (s ∩ W).card < 3 * W.card)
    (hu : 4 * (toggle s u).card < W.card) : ¬ W ⊆ u := by
  intro h
  have hi : W \ s ⊆ toggle s u := by
    intro x hx
    exact mem_union.mpr (.inl (mem_sdiff.mpr
      ⟨h (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩))
  have hw := card_sdiff_add_card_inter W s
  rw [inter_comm W s] at hw
  have hb := card_le_card hi
  omega

/-- One realizable witness can be erased with no multiplicity loss. -/
theorem erase_one (S : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ S, 0 ≤ p s) (β : ℝ) (hb : 0 ≤ β)
    (ratio : ∀ s ∈ S, ∀ t ∈ S, p s ≤ 3 * Real.exp
      (-β * ((s.card : ℝ) - t.card) + (toggle s t).card) * p t)
    (W : Finset α) (closed : ∀ s ∈ S, toggle W s ∈ S) :
    (∑ s ∈ S with 3 * W.card ≤ 4 * (s ∩ W).card, p s) ≤
    3 * Real.exp ((1 - β / 2) * W.card) * ∑ s ∈ S, p s := by
  let T := S.filter (fun s => 3 * W.card ≤ 4 * (s ∩ W).card)
  let c := 3 * Real.exp ((1 - β / 2) * W.card)
  have hc : 0 ≤ c := by unfold c; positivity
  have hinj : Function.Injective (toggle W) :=
    Function.LeftInverse.injective (g := toggle W) (toggle_twice W)
  have hsub : T.image (toggle W) ⊆ S := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact closed s (mem_filter.mp hs).1
  calc
    (∑ s ∈ T, p s) ≤ ∑ s ∈ T, c * p (toggle W s) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hS, hbig⟩ := mem_filter.mp hs
      have hreal : 2 * ((toggle W s).card : ℝ) + W.card ≤ 2 * (s.card : ℝ) := by
        exact_mod_cast drop_bound hbig
      have hT := closed s hS
      apply (ratio s hS _ hT).trans
      apply mul_le_mul_of_nonneg_right _ (hp _ hT)
      unfold c
      rw [toggle_distance]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hreal hb]
    _ = c * ∑ t ∈ T.image (toggle W), p t := by
      rw [sum_image hinj.injOn, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hp t ht)) hc

/-- Sum over the bad syndromes, allowing arbitrary overlapping witnesses. -/
theorem erase_all (S F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ S, 0 ≤ p s) (β : ℝ) (hb : 0 ≤ β)
    (ratio : ∀ s ∈ S, ∀ t ∈ S, p s ≤ 3 * Real.exp
      (-β * ((s.card : ℝ) - t.card) + (toggle s t).card) * p t)
    (closed : ∀ W ∈ F, ∀ s ∈ S, toggle W s ∈ S) :
    (∑ s ∈ S with ∃ W ∈ F, 3 * W.card ≤ 4 * (s ∩ W).card, p s) ≤
    (∑ W ∈ F, 3 * Real.exp ((1 - β / 2) * W.card)) * ∑ s ∈ S, p s := by
  rw [sum_filter, sum_mul]
  calc
    _ ≤ ∑ s ∈ S, ∑ W ∈ F, if 3 * W.card ≤ 4 * (s ∩ W).card then p s else 0 := by
      apply sum_le_sum
      intro s hs
      have ht : ∀ W ∈ F, 0 ≤ (if 3 * W.card ≤ 4 * (s ∩ W).card then p s else 0) :=
        fun _ _ => by split <;> simp [hp s hs]
      split
      · rename_i hex
        obtain ⟨W, hW, hhit⟩ := hex
        simpa [hhit] using single_le_sum ht hW
      · exact sum_nonneg ht
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro W hW
      rw [← sum_filter]
      exact erase_one S p hp β hb ratio W (closed W hW)

end DenseMemory

#print axioms DenseMemory.erase_all
#print axioms DenseMemory.below_margin

namespace DenseMemory
variable {α γ : Type*} [DecidableEq α]

/-- Signed polymer sums stay positive, and deletion has controlled cost.
    The recurrence lists the polymers containing a specified site.
    The deleted set N g can include the already erased site. -/
theorem deletion (Z : Finset α → ℝ) (z : γ → ℝ)
    (N : γ → Finset α) (atSite : Finset α → α → Finset γ)
    (base : Z ∅ = 1)
    (step : ∀ U, ∀ x ∈ U, Z U = Z (U.erase x) +
      ∑ g ∈ atSite U x, z g * Z (U.erase x \ N g))
    (small : ∀ U, ∀ x ∈ U, (∑ g ∈ atSite U x, |z g| * 2 ^ (N g).card) ≤ 1/2)
    (U : Finset α) : ∀ D : Finset α,
      0 < Z (U \ D) ∧ Z (U \ D) ≤ 2 ^ D.card * Z U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have one : ∀ x ∈ U, 0 < Z U ∧ Z (U.erase x) ≤ 2 * Z U := by
      intro x hx
      have h := ih _ (erase_ssubset hx)
      have hp : 0 < Z (U.erase x) := by simpa using (h ∅).1
      have hc : |∑ g ∈ atSite U x, z g * Z (U.erase x \ N g)| ≤
          1/2 * Z (U.erase x) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (small U x hx) hp.le)
        rw [sum_mul]
        apply sum_le_sum
        intro g _
        rw [abs_mul, abs_of_pos (h (N g)).1, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h (N g)).2 (abs_nonneg _)
      rw [step U x hx]
      constructor <;> linarith [(abs_le.mp hc).1]
    intro D
    by_cases hit : ∃ x ∈ U, x ∈ D
    · obtain ⟨x,hx,hd⟩ := hit
      have heq : U \ D = U.erase x \ D.erase x := by
        ext y
        simp only [mem_sdiff, mem_erase]
        by_cases hy : y = x
        · subst y; simp [hd]
        · simp [hy]
      rw [heq]
      have h := ih _ (erase_ssubset hx) (D.erase x)
      refine ⟨h.1, h.2.trans ?_⟩
      apply le_trans (mul_le_mul_of_nonneg_left (one x hx).2 (by positivity))
      rw [← mul_assoc, ← pow_succ, card_erase_of_mem hd, Nat.sub_add_cancel (card_pos.mpr ⟨x,hd⟩)]
    · have heq : U \ D = U := by
        ext x
        rw [mem_sdiff]
        exact ⟨And.left, fun hx => ⟨hx, fun hd => hit ⟨x,hx,hd⟩⟩⟩
      have hp : 0 < Z U := by
        rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
        · rw [h, base]; norm_num
        · exact (one x hx).1
      rw [heq]
      exact ⟨hp, le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))⟩

end DenseMemory

#print axioms DenseMemory.deletion
