import CoulombR12.ElasticEnergy.Buffer

/-! Use the backward core to witness incoming weight, transferring its speed to the outgoing branch exactly. -/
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

open Returns (Seed)
variable {U V : R3} {l : ℝ}

lemma seed_mem
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (lag : Initial.lag F ≤ |t-s|)
    (hw : ‖U‖ = ‖V‖) (dir : s ≤ t ∨ U = V)
    (out : inside R (seed e s V)) (back : inside R (seed e s U))
    (ls : S.s n / 2 ≤ W₀.θ (F.toDensity.move s 0 (SignedFlight.first P e s U)))
    (rs : S.s n / 2 ≤ W₀.θ (F.toDensity.move s 0 (SignedFlight.second P e s U)))
    (far : dist (F.toDensity.move s t (SignedFlight.second P e s V)).1
      (F.toDensity.move s t (SignedFlight.first P e s V)).1 ≤ p) :
    seed e s V ∈ ElasticVolume.allowed F S R (Initial.lag F) p n := by
  refine ⟨⟨⟨⟨hs,out.2.1.le,out.2.2.le,t,ht,lag,?_⟩,out.1.le,_,_,back.2.1.le,
      back.2.2.le,scatter e s hw,ls,rs⟩,?_⟩,?_,?_⟩
  · rw [dist_comm] at far;exact far
  · rcases dir with i|rfl
    · rw [abs_of_nonneg (sub_nonneg.mpr i)] at lag
      refine Or.inr ⟨t,ht,lag,?_⟩
      rw [dist_comm] at far
      exact far
    exact Or.inl ((half_pos (S.pos n)).trans_le ls)
  · exact ⟨hs,mem_ball_zero_iff.mpr out.1⟩
  exact ⟨mem_ball_zero_iff.mpr out.2.1,mem_ball_zero_iff.mpr out.2.2⟩

include d₁ hb db in
theorem launch (all : ∀ {c t' : ℝ}, Arc f s c t' H (slope f.c C₇) →
      Journey F cal₀ f C₇ β G s c t' K) (leg : Arc f s b t H (slope f.c C₇))
    (ht : t ∈ Icc 0 P.t₁) (lag : f.lag/2 ≤ |t-s|) (h : H ≤ s) (ss : f.ss ≤ 1)
    (buf : Buffer F S p n) (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (ran : TreeVolume.Ranges P F.base A β e.left e.right s)
    (c : 16/slope cal₀.c C₇ ≤ P.N^τ) (lim : τ+4*α ≤ 1/2)
    (tol : P.N^(-2*α) ≤ p)
    (hit : drift cal₀ C₇*G + P.r e.left e.right t + drift cal₀ C₇*G ≤ p) :
    seed e s (K.v b) ∈ ElasticVolume.allowed F S (bound F.base β cal₀) (Initial.lag F) p n := by
  have inc := d₁.toCenter.incoming ss
  rw [min_eq_left h] at inc
  have jo := all inc
  have jr := all leg
  have dd : |s-H-s| = H := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos d₁.toCenter.short]
  have costs := speeds d₁ jr.toMotion jo.toMotion hb db inc.mid dd c lim
  obtain ⟨U,len,v⟩ := to_length (K.v (s-H)) (K.v b)
  have move := variation e s U (K.v (s-H))
  rw [v] at move
  have sub : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right d₁.actual.stop
  have u : drift cal₀ C₇*G ≤ p := by
    have g := (norm_nonneg _).trans jo.left
    have z : 0 ≤ P.r e.left e.right t := norm_nonneg _
    linarith only [g,z,hit]
  have bnd := (jr.limit b (sub hb)).trans (mul_le_of_le_one_right
    (by unfold speedCost;positivity) f.hQ1)
  rw [d₁.cell] at lag
  have dir : s ≤ t ∨ U = K.v b := by
    rcases le_total s t with e|e
    · exact Or.inl e
    have mb := leg.middle
    rw [uIcc_of_ge e] at mb
    rw [abs_of_nonpos (sub_nonpos.mpr mb.2)] at db
    have nb : b = s-H := by linarith
    rw [← nb,sub_self,abs_zero,norm_eq_zero,sub_eq_zero] at v
    exact Or.inr v
  exact seed_mem (sub d₁.date) (sub ht) lag len dir (size cal₀ ran bnd)
    (size cal₀ ran (len.trans_le bnd))
    (weight buf (sub d₁.date) (ini _) (move.1.trans (costs.trans tol)) (jo.left.trans u))
    (weight buf (sub d₁.date) (ini _) (move.2.trans (costs.trans tol)) (jo.right.trans u))
    ((JumpReading.dist_le e jr.left jr.right).trans hit)

end
end CoulombR12.ElasticEnergy
