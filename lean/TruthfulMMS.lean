import Mathlib

/-! Exact arithmetic certificates for the three-agent MMS results.
The profile support lemmas use counts of the two B, two D and two U goods.
Menu counts are calculated directly from the four words in the paper. -/

namespace TruthfulMMS

structure Bundle where
  b : ℕ
  d : ℕ
  u : ℕ

def feasible (x y z : Bundle) : Prop :=
  x.b + y.b + z.b ≤ 2 ∧ x.d + y.d + z.d ≤ 2 ∧ x.u + y.u + z.u ≤ 2

def hVal (x : Bundle) := 4 * x.b + x.d + x.u
def lVal (x : Bundle) := x.b + 4 * x.d + x.u

/-- Both singleton B and D+U+U fall below the perturbed threshold. -/
theorem thresholds (α : ℝ) (h : 5 / 6 < α) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 5 + ε < 6 * α := by
  refine ⟨min (1 / 2) ((6 * α - 5) / 2), lt_min (by norm_num) (by linarith), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · linarith [min_le_right (1 / 2 : ℝ) ((6 * α - 5) / 2)]

def aSupport (x : Bundle) : Prop :=
  2 ≤ x.b + x.d + x.u ∧ (1 ≤ x.b ∨ 2 ≤ x.d)

theorem support_of_threshold (x : Bundle) (ε α : ℝ) (hε : 0 < ε)
    (hα : 5 + ε < 6 * α) (hu : x.u ≤ 2)
    (fair : 6 * α ≤ (5 + ε) * x.b + 3 * x.d + x.u) : aSupport x := by
  constructor
  · by_contra! h
    have hsize : (x.b : ℝ) + x.d + x.u ≤ 1 := by exact_mod_cast (show x.b + x.d + x.u ≤ 1 by omega)
    nlinarith [mul_nonneg (show 0 ≤ 5 + ε by linarith) (sub_nonneg.mpr hsize),
      mul_nonneg (show 0 ≤ 2 + ε by linarith) (Nat.cast_nonneg (α := ℝ) x.d),
      mul_nonneg (show 0 ≤ 4 + ε by linarith) (Nat.cast_nonneg (α := ℝ) x.u)]
  · by_contra! h
    obtain ⟨hb, hd⟩ := h
    have hb0 : x.b = 0 := by omega
    have hd1 : (x.d : ℝ) ≤ 1 := by exact_mod_cast (show x.d ≤ 1 by omega)
    have hu2 : (x.u : ℝ) ≤ 2 := by exact_mod_cast hu
    simp only [hb0, Nat.cast_zero, mul_zero, zero_add] at fair
    linarith

theorem switched_h_value (a l h : Bundle) (f : feasible a l h) (s : aSupport a)
    (fl : 4 ≤ lVal l) (fh : 4 ≤ hVal h) : 5 ≤ hVal a := by
  unfold feasible at f
  unfold aSupport at s
  unfold lVal at fl
  unfold hVal at fh ⊢
  omega

theorem switched_a_bundle (a h k : Bundle) (f : feasible a h k) (s : aSupport a)
    (fh : 4 ≤ hVal h) (fk : 4 ≤ hVal k) : a.b = 0 ∧ a.d = 2 := by
  unfold feasible at f
  unfold aSupport at s
  unfold hVal at fh fk
  omega

theorem homogeneous_complete (x y z : Bundle) (f : feasible x y z)
    (hx : 4 ≤ hVal x) (hy : 4 ≤ hVal y) (hz : 4 ≤ hVal z) :
    x.b + y.b + z.b = 2 ∧ x.d + y.d + z.d = 2 ∧ x.u + y.u + z.u = 2 := by
  unfold feasible at f
  unfold hVal at hx hy hz
  omega

theorem cross_value (x : Bundle) (hd : x.d ≤ 2) : lVal x ≤ hVal x + 6 := by
  unfold hVal lVal
  omega

/-- Collect the twelve named gain differences by their incident profiles.
The arguments are unscaled contributions in the four rows of Table 1. -/
theorem named_dual (ε z : ℝ) (l a : Fin 3 → ℝ) (s : Fin 6 → ℝ)
    (hz : 18 + 2*ε ≤ z) (hl : ∀ i, -18 ≤ l i) (ha : ∀ i, 2 ≤ a i)
    (hs : ∀ i, 5 ≤ s i) :
    ε/6 ≤ (z + (∑ i, l i) + (∑ i, a i) + (∑ i, s i))/12 := by
  have lowerL := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  have lowerA := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  have lowerS := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  norm_num at lowerL lowerA lowerS
  linarith

/-- Three deviation orbits have weights 1/2, 1/4, 1/4. -/
theorem dual_floor (ε x y rh rl ra : ℝ)
    (h : x - 2 ≤ 2 * rh) (l : y - x - 6 ≤ rl)
    (a : 8 + 2 * ε / 3 - y ≤ ra) :
    ε / 6 ≤ rh / 2 + rl / 4 + ra / 4 := by linarith

theorem positive_regret (ε x y rh rl ra : ℝ) (he : 0 < ε)
    (h : x - 2 ≤ 2 * rh) (l : y - x - 6 ≤ rl)
    (a : 8 + 2 * ε / 3 - y ≤ ra) : 0 < max rh (max rl ra) := by
  have bound := dual_floor ε x y rh rl ra h l a
  linarith [le_max_left rh (max rl ra), le_trans (le_max_left rl ra) (le_max_right rh _),
    le_trans (le_max_right rl ra) (le_max_right rh _)]

/-- The range is taken over all permitted u for fixed positive c. -/
theorem balanced_pair (c : ℝ) (hc : 0 < c) :
    IsLeast {z : ℝ | ∃ u : ℝ, 0 < u ∧ u ≤ c ∧
      z = max (1 - u / (2*c)) (1/2 + u/c)} (5/6) := by
  constructor
  · refine ⟨c/3, by linarith, by linarith, ?_⟩
    have h₁ : c / 3 / (2*c) = 1/6 := by
      field_simp
      ring
    have h₂ : c / 3 / c = 1/3 := by field_simp
    rw [h₁, h₂]
    norm_num
  · rintro z ⟨u, _, _, rfl⟩
    have h : u / (2*c) = (u/c)/2 := by ring
    rw [h]
    linarith [le_max_left (1-u/c/2) (1/2+u/c), le_max_right (1-u/c/2) (1/2+u/c)]

/-! First and repeating blocks. Counts take the first t characters of a word. -/
abbrev OptionId := Fin 4
def firstBlock : OptionId → String := !["CPQQPQQPQ", "PCQQPQQQP", "PQCPQCCQC", "PQCCQPQQP"]
def nextBlock : OptionId → String := !["QPQQPQQPQ", "QCQQPQQQP", "PQCPQCCQC", "QQPQQPQQP"]
def hits (word : String) (a : Char) (t : ℕ) : ℕ := (word.toList.take t).count a

abbrev Counts := OptionId → Char → ℕ
def afterFirst (r : ℕ) : Counts := fun s a =>
  hits (firstBlock s) a 9 + hits (nextBlock s) a r
def increment : Counts := fun s a => hits (nextBlock s) a 9
def menuCount (t : ℕ) : Counts :=
  if t < 9 then fun s a => hits (firstBlock s) a t
  else fun s a => afterFirst ((t-9)%9) s a + ((t-9)/9) * increment s a

/-- Weighted chooser inequality and six suffix inequalities for the passive roles. -/
def PrefixBounds (t : ℕ) (n : Counts) : Prop :=
  2*t ≤ 2*n 0 'C' + 2*n 1 'C' + 4*n 2 'C' + n 3 'C' ∧
  2*(t-1) ≤ 6*n 0 'P' ∧ 2*(t-2) ≤ 3*n 0 'Q' ∧
  2*t ≤ 9*n 1 'P' ∧ 2*(t-2) ≤ 3*n 1 'Q' ∧
  2*t ≤ 9*n 2 'P' ∧ 2*(t-1) ≤ 6*n 2 'Q'

instance (t : ℕ) (n : Counts) : Decidable (PrefixBounds t n) := by
  unfold PrefixBounds
  infer_instance

private theorem initial : ∀ j : Fin 9, PrefixBounds j (fun s a => hits (firstBlock s) a j) := by
  decide

private theorem residual : ∀ j : Fin 9, PrefixBounds (9 + j.val) (afterFirst j) := by
  decide

private theorem extend (r k : ℕ) (n : Counts) (h : PrefixBounds (9+r) n) :
    PrefixBounds (9+r+9*k) (fun s a => n s a + k*increment s a) := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  unfold PrefixBounds
  change 2*(9+r+9*k) ≤ 2*(n 0 'C'+k*0) + 2*(n 1 'C'+k*1) +
      4*(n 2 'C'+k*4) + (n 3 'C'+k*0) ∧
    2*(9+r+9*k-1) ≤ 6*(n 0 'P'+k*3) ∧ 2*(9+r+9*k-2) ≤ 3*(n 0 'Q'+k*6) ∧
    2*(9+r+9*k) ≤ 9*(n 1 'P'+k*2) ∧ 2*(9+r+9*k-2) ≤ 3*(n 1 'Q'+k*6) ∧
    2*(9+r+9*k) ≤ 9*(n 2 'P'+k*2) ∧ 2*(9+r+9*k-1) ≤ 6*(n 2 'Q'+k*3)
  omega

theorem menu_prefixes (t : ℕ) : PrefixBounds t (menuCount t) := by
  by_cases h : t < 9
  · simpa only [menuCount, if_pos h] using initial ⟨t,h⟩
  · let r : Fin 9 := ⟨(t-9)%9, Nat.mod_lt _ (by decide)⟩
    have z := extend r ((t-9)/9) (afterFirst r) (residual r)
    have eq : 9 + r.val + 9*((t-9)/9) = t := by dsimp [r]; omega
    rw [eq] at z
    simpa only [menuCount, if_neg h, r] using z

/-- Abel summation with a boundary term, before setting the terminal value to zero. -/
theorem abel (v f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, v j * (f (j+1) - f j) =
      v m * f m - v 0 * f 0 +
      ∑ j ∈ Finset.range m, (v j - v (j+1)) * f (j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, ih]
    ring

/-- Summing prefix comparisons against nonnegative successive value differences. -/
theorem prefix_weighting {m : ℕ} (gap f g : Fin m → ℝ)
    (hg : ∀ i, 0 ≤ gap i) (h : ∀ i, f i ≤ g i) :
    ∑ i, gap i * f i ≤ ∑ i, gap i * g i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hg i)

/-- Once the chooser's weighted prefix bound is summed, choosing a best
bundle converts it into the deterministic ex-post guarantee. -/
theorem chooser_factor (a b c d best total μ : ℝ)
    (ha : a ≤ best) (hb : b ≤ best) (hc : c ≤ best) (hd : d ≤ best)
    (hw : 2*total ≤ 2*a + 2*b + 4*c + d) (hm : 3*μ ≤ total) :
    2*μ/3 ≤ best := by linarith

/-- Role counts in the residual PQQ sequence, computed in full triples and a tail. -/
theorem residual_picks (t : ℕ) :
    t ≤ 3 * (t/3 + hits "PQQ" 'P' (t%3)) ∧
    2*(t-1) ≤ 3 * (2*(t/3) + hits "PQQ" 'Q' (t%3)) := by
  have h : t%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases z : t%3 <;> simp [hits] <;> omega

theorem mms_from_suffix (pay suffix μ k : ℝ) (hk : 0 < k)
    (hp : 2*suffix ≤ 3*k*pay) (hs : k*μ ≤ suffix) : 2*μ/3 ≤ pay := by
  by_contra! h
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem cuq_strict (α : ℝ) (h : 1/2 < α) :
    ∃ τ : ℝ, 0 < τ ∧ 1 + 6*τ < 2*α ∧ 2 + 7*τ < 4*α := by
  refine ⟨(2*α-1)/12, ?_, ?_, ?_⟩ <;> linarith

/-- At >1/2 the two uniform agents each require two items. If the first
misses the leaders, her fair bundle must then have at least three items. -/
theorem cuq_support (a b c leaders : ℕ) (supply : a+b+c ≤ 6) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (ha : leaders = 0 → 3 ≤ a) : 1 ≤ leaders := by omega

theorem cuq_marginals_impossible {m : ℕ} (p x y : Fin m → ℝ)
    (prob : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (support : ∀ i, 1 ≤ x i + y i)
    (first : ∑ i, p i * x i = 1/3) (second : ∑ i, p i * y i = 1/3) : False := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (support i) (prob i))
  simp only [mul_one, mul_add, Finset.sum_add_distrib, total, first, second] at h
  norm_num at h

/-- Each full PQRR cycle and every terminal partial cycle meet the three
role-specific lower bounds on prefixes of the relevant suffixes. -/
theorem cuq_prefixes (t : ℕ) :
    t ≤ 4 * (t/4 + hits "PQRR" 'P' (t%4)) ∧
    t-1 ≤ 4 * (t/4 + hits "PQRR" 'Q' (t%4)) ∧
    t-2 ≤ 2 * (2*(t/4) + hits "PQRR" 'R' (t%4)) := by
  have h : t%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases z : t%4 <;> simp [hits] <;> omega

#print axioms thresholds
#print axioms support_of_threshold
#print axioms switched_h_value
#print axioms switched_a_bundle
#print axioms homogeneous_complete
#print axioms cross_value
#print axioms named_dual
#print axioms dual_floor
#print axioms positive_regret
#print axioms balanced_pair
#print axioms menu_prefixes
#print axioms abel
#print axioms prefix_weighting
#print axioms chooser_factor
#print axioms residual_picks
#print axioms mms_from_suffix
#print axioms cuq_strict
#print axioms cuq_support
#print axioms cuq_marginals_impossible
#print axioms cuq_prefixes

end TruthfulMMS
