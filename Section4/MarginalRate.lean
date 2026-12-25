import CoulombR3.Section4.MarginalUniform
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def TVRate (B : ExtendedBackground) (ε C d : ℝ) :=
  ∀ {n k : ℕ}, 0 < k → ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
    distance B kn t ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))

lemma TVRate.supremum (h : TVRate B ε C d) (kp : 0 < k) (kn : k ≤ n) :
    bulkSupOn (distance B kn) B.T ≤
      C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2)) :=
  sup_le B.hT.le (h kp kn)

lemma TVRate.limit (h : TVRate B ε C d) (dp : 0 < d) (small : ε < 1/12)
    (kp : 0 < k) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 B.T,
      distance B kn t < δ := by
  have b := ((decay_power (show -(1/2:ℝ)+ε/2 < 0 by linarith)).const_mul (k:ℝ)).sqrt
  have e := ((decay_power (neg_neg_of_pos dp)).const_mul C).add (b.const_mul C)
  simp only [mul_zero,Real.sqrt_zero,add_zero] at e
  intro δ u
  exact (e.eventually (gt_mem_nhds u)).mono fun n a kn t ht => (h kp kn t ht).trans_lt a

lemma from_full [IsProbabilityMeasure μ] {H : Set X} (m : MeasurableSet H)
    (a : 1-b ≤ μ.real H) : μ.real Hᶜ ≤ b := by
  rw [probReal_compl_eq_one_sub m]
  linarith

lemma rate_case [IsProbabilityMeasure μ] {H : Set X} (m : MeasurableSet H)
    (a : 1-b ≤ μ.real H) (bp : 0 ≤ b) (p : 0 ≤ s) (z : r ≤ 1)
    (f : 1/2 ≤ μ.real H → r ≤ μ.real Hᶜ+D*s) (dp : 0 < D) :
    r ≤ 2*b + D*s := by
  by_cases v : 1/2 ≤ μ.real H
  · exact (f v).trans (add_le_add (by linarith [from_full m a]) le_rfl)
  exact z.trans ((show 1 ≤ 2*b by linarith).trans (le_add_of_nonneg_right (mul_nonneg dp.le p)))

/-- The event is conditioned only when it has at least half the mass.
Otherwise the polynomial error already pays for total variation one. -/
theorem tv_rate (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (f : P.f = G.f) (ep : 0 < ε) (h : High G.extended (fun _ => Rates.Good G.extended C c ε)) :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ TVRate G.extended ε L d := by
  obtain ⟨D,d,bp,dp,b⟩ := all_sizes (event_high h)
  let R := max C G.extended.C0
  let L := max (2*D) (constant P R)
  refine ⟨L,d,lt_of_lt_of_le (constant_pos P R) (le_max_right ..),dp,?_⟩
  intro n k kp kn t ht
  have np := kp.trans_le kn
  have g : 1-D*(n:ℝ)^(-d) ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n) :=
    (b n np).trans (measureReal_mono (fun _ hy => High.valid hy))
  have a : P.f t = G.extended.f t :=
    (congrFun f t).trans (G.f_eq ht).symm
  have l := rate_case (event_m _ _ _ _ n) g (by positivity)
    (Real.sqrt_nonneg ((k:ℝ)*scale n ε))
    (distance_one (B:=G.extended) (by exact_mod_cast np) kn ht)
    (one_time G P ht a kp kn ep (le_max_left C G.extended.C0)) (constant_pos P R)
  rw [←mul_assoc] at l
  rw [show -(1/2:ℝ)+ε/2 = Energy.expo ε by unfold Energy.expo;ring]
  exact l.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))

end
end CoulombR3.Section4.Marginal
