import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The symmetric two-arm theorem. The two points at the ends of the top segment
are included by the parameters 0 and 1. No simplicity assumption is needed.
For real pairs we use the Euclidean formula explicitly, since the default
product norm is the maximum of the two coordinate norms.
-/

open Set

noncomputable section

namespace TwoArm

def curve (g : ℝ → ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | (∃ y ∈ Icc 0 H, p = (g y, y)) ∨
       (∃ y ∈ Icc 0 H, p = (-g y, y)) ∨
       (∃ t ∈ Icc (0 : ℝ) 1, p = ((1 - t) * (-g H) + t * g H, H))}

def euclidean (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

private lemma top_mem {g : ℝ → ℝ} {H x : ℝ} (h : 0 < g H)
    (lo : -g H ≤ x) (hi : x ≤ g H) : (x, H) ∈ curve g H := by
  have hp : 0 < 2 * g H := by linarith
  refine Or.inr (Or.inr ⟨(x + g H) / (2 * g H), ?_, ?_⟩)
  · exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
  · apply Prod.ext
    · dsimp
      field_simp
      ring
    · rfl

-- Accumulating a uniform drop along an explicitly given sequence.
private lemma drop_impossible (x : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (hpos : ∀ n, 0 < x n) (step : ∀ n, d ≤ x n - x (n+1)) : False := by
  have sum : ∀ n : ℕ, (n : ℝ) * d ≤ x 0 - x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [step n]
  obtain ⟨N, hN⟩ := exists_nat_gt (x 0 / d)
  have big : x 0 < (N : ℝ) * d := (div_lt_iff₀ hd).mp hN
  linarith [sum N, hpos N]

-- The step function chooses a preimage strictly between 0 and its input.
-- The sequence is defined by recursion on the subtype of interior heights.
private lemma backward {g h : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hc : ContinuousOn h (Icc 0 m)) (hz : h 0 = 0)
    (heq : ∀ y, h y = y + 2 * g y)
    (gp : ∀ y ∈ Ioo 0 m, 0 < g y)
    (neg : ∀ y ∈ Ioo 0 m, g (h y) - g y < 0) : False := by
  let S := ↥(Ioo (0 : ℝ) m)
  have pre : ∀ x : S, ∃ y : S, h y = (x : ℝ) ∧ (y : ℝ) < x := by
    intro x
    have xl : 0 < (x : ℝ) := x.property.1
    have xr : (x : ℝ) < m := x.property.2
    have up : (x : ℝ) < h x := by
      rw [heq]
      linarith [gp x x.property]
    have sub : Icc (0 : ℝ) x ⊆ Icc 0 m := fun _ hy =>
      ⟨hy.1, hy.2.trans xr.le⟩
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc xl.le (hc.mono sub)
      (show (x : ℝ) ∈ Icc (h 0) (h x) from ⟨by rw [hz]; exact xl.le, up.le⟩)
    have yl : 0 < y := lt_of_le_of_ne hy.1 (by
      intro e
      rw [← e, hz] at ey
      exact xl.ne ey)
    have yr : y < (x : ℝ) := lt_of_le_of_ne hy.2 (by
      intro e
      rw [e] at ey
      exact up.ne' ey)
    exact ⟨⟨y, yl, yr.trans xr⟩, ey, yr⟩
  let nextX : S → S := fun x => Classical.choose (pre x)
  let X : ℕ → S := Nat.rec (motive := fun _ => S)
    ⟨m / 2, by constructor <;> linarith⟩ (fun _ z => nextX z)
  let x : ℕ → ℝ := fun n => (X n).val
  have mem : ∀ n, x n ∈ Ioo 0 m := fun n => (X n).property
  have back : ∀ n, h (x (n+1)) = x n :=
    fun n => (Classical.choose_spec (pre (X n))).1
  have inc : ∀ n, g (x n) < g (x (n+1)) := by
    intro n
    have a := neg _ (mem (n+1))
    rw [back n] at a
    linarith
  have lower : ∀ n, g (x 0) ≤ g (x n) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (inc n).le
  apply drop_impossible x (2 * g (x 0)) (by linarith [gp _ (mem 0)])
    (fun n => (mem n).1)
  intro n
  have e := back n
  rw [heq] at e
  linarith [lower (n+1)]

-- Forward iteration stays below H. Summing the increments forces it past H.
private lemma forward {g h : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (heq : ∀ y, h y = y + 2 * g y)
    (gp : ∀ y ∈ Ioo 0 H, 0 < g y)
    (below : ∀ y ∈ Ioo 0 H, h y < H)
    (pos : ∀ y ∈ Ioo 0 H, 0 < g (h y) - g y) : False := by
  let x : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (H / 2) (fun _ z => h z)
  have step : ∀ n, x (n+1) = h (x n) := fun _ => rfl
  have mem : ∀ n, x n ∈ Ioo 0 H := by
    intro n
    induction n with
    | zero =>
      change H / 2 ∈ Ioo 0 H
      constructor <;> linarith
    | succ n ih =>
      rw [step]
      refine ⟨?_, below _ ih⟩
      rw [heq]
      linarith [ih.1, gp _ ih]
  have lower : ∀ n, g (x 0) ≤ g (x n) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [step]
      linarith [pos _ (mem n)]
  have sum : ∀ n : ℕ, (n : ℝ) * (2 * g (x 0)) ≤ x n - x 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, step n, heq]
      linarith [lower n]
  have hd : 0 < 2 * g (x 0) := by linarith [gp _ (mem 0)]
  obtain ⟨N, hN⟩ := exists_nat_gt ((H - x 0) / (2 * g (x 0)))
  have big := (div_lt_iff₀ hd).mp hN
  linarith [sum N, (mem N).2]

-- Mathlib 4.29.0 has no exists_between_of_le_of_le or exists_between_of_lt_of_lt.
-- For the interval IVT, the order of the
-- endpoint values determines whether to use intermediate_value_Icc or its
-- primed version.
private lemma opposite_zero {F : ℝ → ℝ} {m a b : ℝ}
    (hc : ContinuousOn F (Icc 0 m)) (ha : a ∈ Ioo 0 m)
    (hb : b ∈ Ioo 0 m) (fa : 0 ≤ F a) (fb : F b ≤ 0) :
    ∃ y ∈ Ioo 0 m, F y = 0 := by
  rcases le_total a b with hab | hba
  · have sub : Icc a b ⊆ Icc 0 m := fun _ h =>
      ⟨ha.1.le.trans h.1, h.2.trans hb.2.le⟩
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc' hab (hc.mono sub)
      (show (0 : ℝ) ∈ Icc (F b) (F a) from ⟨fb, fa⟩)
    exact ⟨y, ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩, e⟩
  · have sub : Icc b a ⊆ Icc 0 m := fun _ h =>
      ⟨hb.1.le.trans h.1, h.2.trans ha.2.le⟩
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc hba (hc.mono sub)
      (show (0 : ℝ) ∈ Icc (F b) (F a) from ⟨fb, fa⟩)
    exact ⟨y, ⟨hb.1.trans_le hy.1, hy.2.trans_lt ha.2⟩, e⟩

-- Obtain the bottom height and the two upper vertices. In the first case
-- the upper vertices lie on the top segment, in the others on the arms.
private lemma heights (g : ℝ → ℝ) (H : ℝ) (hH : 0 < H)
    (hg : ContinuousOn g (Icc 0 H)) (g0 : g 0 = 0)
    (gp : ∀ y ∈ Ioo 0 H, 0 < g y) :
    ∃ y ∈ Ioo 0 H, (g y, y + 2 * g y) ∈ curve g H ∧
      (-g y, y + 2 * g y) ∈ curve g H := by
  let h : ℝ → ℝ := fun y => y + 2 * g y
  have heq : ∀ y, h y = y + 2 * g y := fun _ => rfl
  have hc : ContinuousOn h (Icc 0 H) :=
    continuousOn_id.add (continuousOn_const.mul hg)
  have hz : h 0 = 0 := by simp [h, g0]
  have gH : 0 ≤ g H := by
    have cl : H ∈ closure (Ioo 0 H) := by
      rw [closure_Ioo hH.ne]
      exact ⟨hH.le, le_rfl⟩
    have gc : ContinuousWithinAt g (Ioo 0 H) H :=
      (hg H ⟨hH.le, le_rfl⟩).mono Ioo_subset_Icc_self
    exact ContinuousWithinAt.closure_le (f := fun _ : ℝ => (0 : ℝ)) (g := g)
      cl continuousWithinAt_const gc (fun y hy => (gp y hy).le)
  have last : H ≤ h H := by rw [heq]; linarith
  obtain ⟨z, zm, ze⟩ := intermediate_value_Icc hH.le hc
    (show H ∈ Icc (h 0) (h H) from ⟨by rw [hz]; exact hH.le, last⟩)
  let roots := Icc (0 : ℝ) H ∩ h ⁻¹' ({H} : Set ℝ)
  have closed : IsClosed roots :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have compact : IsCompact roots :=
    isCompact_Icc.of_isClosed_subset closed (fun _ hmem => hmem.1)
  obtain ⟨m, least⟩ := compact.exists_isLeast ⟨z, zm, ze⟩
  have mm : m ∈ Icc (0 : ℝ) H := least.1.1
  have hit : h m = H := least.1.2
  have mp : 0 < m := lt_of_le_of_ne mm.1 (by
    intro e
    rw [← e, hz] at hit
    exact hH.ne hit)
  have sub : Icc (0 : ℝ) m ⊆ Icc 0 H := Icc_subset_Icc le_rfl mm.2
  have hc' := hc.mono sub
  have below : ∀ y ∈ Ioo 0 m, h y < H := by
    intro y hy
    by_contra! high
    have sy : Icc (0 : ℝ) y ⊆ Icc 0 m := Icc_subset_Icc le_rfl hy.2.le
    obtain ⟨w, wm, we⟩ := intermediate_value_Icc hy.1.le (hc'.mono sy)
      (show H ∈ Icc (h 0) (h y) from ⟨by rw [hz]; exact hH.le, high⟩)
    have mw : m ≤ w := least.2 (show w ∈ roots from ⟨sub (sy wm), we⟩)
    exact hy.2.not_ge (mw.trans wm.2)
  have gp' : ∀ y ∈ Ioo 0 m, 0 < g y :=
    fun y hy => gp y ⟨hy.1, hy.2.trans_le mm.2⟩
  have maps : MapsTo h (Icc 0 m) (Icc 0 H) := by
    intro y hy
    rcases hy.1.eq_or_lt with e | yl
    · rw [← e, hz]
      exact ⟨le_rfl, hH.le⟩
    rcases hy.2.eq_or_lt with e | yr
    · rw [e, hit]
      exact ⟨hH.le, le_rfl⟩
    exact ⟨by rw [heq]; linarith [gp' y ⟨yl, yr⟩], (below y ⟨yl, yr⟩).le⟩
  let F : ℝ → ℝ := fun y => g (h y) - g y
  have fc : ContinuousOn F (Icc 0 m) := (hg.comp hc' maps).sub (hg.mono sub)
  have nonneg : ∃ y ∈ Ioo 0 m, 0 ≤ F y := by
    by_contra! neg
    exact backward mp hc' hz heq gp' neg
  have arms : ∀ y ∈ Ioo 0 m, F y = 0 →
      (g y, h y) ∈ curve g H ∧ (-g y, h y) ∈ curve g H := by
    intro y hy e
    have eq : g (h y) = g y := sub_eq_zero.mp e
    have hh := maps (show y ∈ Icc 0 m from ⟨hy.1.le, hy.2.le⟩)
    exact ⟨Or.inl ⟨h y, hh, by rw [eq]⟩, Or.inr (Or.inl ⟨h y, hh, by rw [eq]⟩)⟩
  rcases mm.2.lt_or_eq with lt | eq
  · by_cases fm : 0 ≤ F m
    · -- Case 1. Both upper points fit on the top segment.
      have gm := gp m ⟨mp, lt⟩
      change 0 ≤ g (h m) - g m at fm
      rw [hit] at fm
      have posH : 0 < g H := by linarith
      refine ⟨m, ⟨mp, lt⟩, ?_⟩
      rw [← heq m, hit]
      exact ⟨top_mem posH (by linarith) (by linarith),
             top_mem posH (by linarith) (by linarith)⟩
    · -- Case 2. The backward sequence gives a nonnegative left endpoint.
      have negm : F m < 0 := lt_of_not_ge fm
      obtain ⟨y₀, hy₀, f₀⟩ := nonneg
      have sy : Icc y₀ m ⊆ Icc 0 m := Icc_subset_Icc hy₀.1.le le_rfl
      obtain ⟨y, hy, fy⟩ := intermediate_value_Icc' hy₀.2.le (fc.mono sy)
        (show (0 : ℝ) ∈ Icc (F m) (F y₀) from ⟨negm.le, f₀⟩)
      have yl := hy₀.1.trans_le hy.1
      have yr : y < m := lt_of_le_of_ne hy.2 (by
        intro e
        rw [e] at fy
        exact negm.ne fy)
      exact ⟨y, ⟨yl, yr.trans lt⟩, arms y ⟨yl, yr⟩ fy⟩
  · -- Case 3. With no zero, the IVT and a nonnegative value force
    -- strict positivity everywhere. Forward iteration rules this out.
    subst m
    have endZero : g H = 0 := by rw [heq] at hit; linarith
    have root : ∃ y ∈ Ioo 0 H, F y = 0 := by
      by_contra none
      obtain ⟨a, ha, fa⟩ := nonneg
      have pos : ∀ b ∈ Ioo 0 H, 0 < F b := by
        intro b hb
        by_contra! fb
        exact none (opposite_zero fc ha hb fa fb)
      exact forward hH heq gp below pos
    obtain ⟨y, hy, fy⟩ := root
    exact ⟨y, hy, arms y hy fy⟩

private lemma not_origin {x y : ℝ} (hy : 0 < y) : ((0, 0) : ℝ × ℝ) ≠ (x, y) := by
  intro eq
  exact hy.ne (congrArg Prod.snd eq)

end TwoArm

open TwoArm

/-- The two arms and their top segment contain a positive-side square.
The vertex C and the set 'curve g H' have separate names to avoid shadowing.
The four directed edges in the proof are (w,0), (0,w), (-w,0), (0,-w). -/
theorem symmetric_two_arm_inscribed_square (g : ℝ → ℝ) (H : ℝ)
    (hH : 0 < H) (hg : ContinuousOn g (Icc 0 H))
    (g0 : g 0 = 0) (gp : ∀ y ∈ Ioo 0 H, 0 < g y) :
    ∃ A B C D : ℝ × ℝ,
      A ∈ curve g H ∧ B ∈ curve g H ∧ C ∈ curve g H ∧ D ∈ curve g H ∧
      euclidean (B - A) = euclidean (C - B) ∧
      euclidean (C - B) = euclidean (D - C) ∧
      euclidean (D - C) = euclidean (A - D) ∧
      dot (B - A) (C - B) = 0 ∧ 0 < euclidean (B - A) ∧ B ≠ D ∧
      (0, 0) ≠ A ∧ (0, 0) ≠ B ∧ (0, 0) ≠ C ∧ (0, 0) ≠ D := by
  obtain ⟨y, hy, hc, hd⟩ := TwoArm.heights g H hH hg g0 gp
  have yi : y ∈ Icc 0 H := ⟨hy.1.le, hy.2.le⟩
  let w := 2 * g y
  have hw : 0 < w := by unfold w; linarith [gp y hy]
  have htop : 0 < y + w := add_pos hy.1 hw
  let A : ℝ × ℝ := (-g y, y)
  let B : ℝ × ℝ := (g y, y)
  let C : ℝ × ℝ := (g y, y + w)
  let D : ℝ × ℝ := (-g y, y + w)
  have ha : A ∈ curve g H := Or.inr (Or.inl ⟨y, yi, rfl⟩)
  have hb : B ∈ curve g H := Or.inl ⟨y, yi, rfl⟩
  have ab : B - A = (w, 0) := by
    ext <;> simp [A, B, w]
    ring
  have bc : C - B = (0, w) := by
    ext <;> simp [C, B]
  have cd : D - C = (-w, 0) := by
    ext <;> simp [C, D, w]
    ring
  have da : A - D = (0, -w) := by
    ext <;> simp [A, D]
  have bd : B ≠ D := by
    intro e
    have sameHeight : y = y + w := congrArg Prod.snd e
    linarith
  refine ⟨A, B, C, D, ha, hb, hc, hd, ?_, ?_, ?_, ?_, ?_, bd,
    TwoArm.not_origin hy.1, TwoArm.not_origin hy.1,
    TwoArm.not_origin htop, TwoArm.not_origin htop⟩
  · rw [ab, bc]
    simp [euclidean]
  · rw [bc, cd]
    simp [euclidean]
  · rw [cd, da]
    simp [euclidean]
  · rw [ab, bc]
    simp [dot]
  · rw [ab]
    simpa only [euclidean, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq hw.le] using hw
