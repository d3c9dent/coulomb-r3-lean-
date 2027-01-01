import CoulombR12.ElasticVolume.Strip

/-! The distant visit leaves a complete core interval on the chosen side of the central pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticEnergy
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}
open CoreEstimate (Motion)
variable {K' : KeplerSolution} {α r₁ r₂ : ℝ}
    (d₁ : Input cal₀ f β C₇ s H G)
    (m₁ : Motion F.base cal₀ f s β K)
    (m₂ : Motion F.base cal₀ f s β K')
    (hb : b ∈ Icc 0 P.t₁) (db : |b-s| = H)

lemma distant (g : Center f C₇ s H)
    (st : P.t₁ ≤ T) (ht : t ∈ Icc 0 P.t₁) (far : f.lag/2 ≤ |t-s|)
    (d : P.r e.left e.right t ≤ r) (rp : radius P.N f.Q ≤ r) :
    ∃ (k : Bool) (v : ℝ), Arc f s (s+PinDensity.duration T H k s) v H (slope f.c C₇) ∧
      |s+PinDensity.duration T H k s-s| = H ∧
      f.lag/2 ≤ |v-s| ∧ P.r e.left e.right v ≤ r := by
  have sub : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right st
  obtain ⟨k,mb,db⟩ := JumpArc.target_date (sub g.date) (sub ht) g.short (g.small.trans far)
  let b := s+PinDensity.duration T H k s
  have hb : b ∈ Icc 0 P.t₁ := uIcc_subset_Icc g.date ht mb
  have e₀ := g.near hb db.ge (db.le.trans (g.small.trans (half_le_self f.law.lp.le)))
  obtain ⟨v,hv,o,z⟩ := JumpArc.first_hit (f.r_cont.mono (uIcc_subset_Icc hb ht)) e₀
  have h := uIcc_subset_Icc hb ht hv
  have p : b ∈ uIcc s v := by
    rcases le_total s t with a|a
    · rw [uIcc_of_le a] at mb
      rw [uIcc_of_le mb.2] at hv
      exact mem_uIcc.mpr (Or.inl ⟨mb.1,hv.1⟩)
    rw [uIcc_of_ge a] at mb
    rw [uIcc_of_ge mb.1] at hv
    exact mem_uIcc.mpr (Or.inr ⟨hv.2,mb.2⟩)
  refine ⟨k,v,⟨g.date,h,p,db.le,Or.inr z⟩,db,?_⟩
  rcases o with rfl|o
  · exact ⟨far,d⟩
  refine ⟨?_,o.le.trans ((mul_le_of_le_one_left (Marks.radius_pos P.hN f.hQ).le g.low).trans rp)⟩
  by_contra! w
  exact o.le.not_gt (g.near h (db.ge.trans (SignedFlight.between mb hv))
    (w.le.trans (half_le_self f.law.lp.le)))

lemma full (g : Center f C₇ s H)
    (st : P.t₁ ≤ T) (nn : 1 ≤ P.N) (vp : 0 ≤ ν) (h : P.N^(-2*ν) ≤ f.ss) :
    ∃ (k : Bool) (v : ℝ), Arc f s (s+PinDensity.duration T H k s) v H (slope f.c C₇) ∧
      |s+PinDensity.duration T H k s-s| = H ∧
      f.lag/2 ≤ |v-s| ∧ P.r e.left e.right v ≤ Marks.wide P.N ν f.Q := by
  obtain ⟨t,h₁,h₂,h₃⟩ := JumpArc.visits s f nn vp h
  exact distant g st h₁ h₂ h₃ (le_mul_of_one_le_right
    (Marks.radius_pos P.hN f.hQ).le (Real.one_le_rpow nn vp))

end
end CoulombR12.ElasticEnergy
