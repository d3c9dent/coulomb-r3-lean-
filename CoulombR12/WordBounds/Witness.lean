import CoulombR12.WordBounds.Prepare
import CoulombR12.WordBounds.Lag

/-! Only the strict test for the indicated cycle parameters is excluded. All physical multiplier and short-tree estimates are proved from the prefix and rank control. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}
open Moments (clock spread spread_pos)
variable {C₁ x y : ℝ} {g : ℕ}

/-- Standing single-history conditions for the fixed support inequality.
One cycle test suffices. The bounds on smaller trees will follow from rank control. -/
structure Conditions (D : Calibration B) (w : Coordinates.Range) (A : Settings) (Λ : Finset ℝ)
    (C₁ D₀ Z x y : ℝ) (g : ℕ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  prior : Marks.Prefix.{0} D P w.β w.γ A.A C₁ A.Tbar A.ψ Λ w.p
  rank : Graph.controlled w B A D₀ Z hn f P.t₁
  test : ¬ Sync.Test (· < ·) ⊤ (clock B A ∘ f) (sums B A f P.t₁) (Sync.size g y)
    (P.N^(-x)) (P.N^y) (P.N^(-(2*x)))

theorem Conditions.views (s : Conditions D w A Λ C₁ D₀ Z x y g hn f) :
    Centres.Views B w A P := by
  obtain ⟨_,_,_,_,_,h⟩ := s.prior.data
  exact fun e _ ht => view_of_groups h.physical hn A.ap h.bulk.2.1 e ht.1 ht.2

theorem witness (supply : D.Supply.{0} w.β) (reg : Regime w D A)
    (pp : ∀ ν ∈ Λ, 0 < ν) (mem : w.p.nu ∈ Λ) (cp : 0 < C₁) (dp : 0 < d) (dl : d < w.p.nu)
    (xp : 0 < x) (xy : x < y) (yp : y < w.p.lam/10) (g : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {D₀ Z : ℝ},
      Pruning.SmallTrees w D₀ Z (Sync.size g y) n →
      ∀ {P : GroupSystem n} {hn : 3 ≤ n} {f : Sym2 (Fin n) → LocalEdge P},
        Conditions D w A Λ C₁ D₀ Z x y g hn f → Witness D w A Λ d M f (Sync.size g y) := by
  have p : 0 < Scales.maximum w := (Lag.apart w).1.trans (Lag.apart w).2.1
  have u : 0 ≤ A.κ ∧ 0 ≤ 10*A.a := le_min_iff.mp (p.le.trans reg.room)
  have hz : 10*w.p.lam ≤ A.ζ := w.hz.trans_eq reg.inheritZ.symm
  have bz : y < A.ζ := by linarith [w.p.hlam_pos]
  have hu : A.ζ < 1/100 := reg.inheritZ.trans_lt w.hu'
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ),ready B A w supply reg.tol reg.shrink
    reg.narrow reg.gamma cp pp mem dp dl, CycleTimes.lemma_span supply reg.tol reg.shrink
      pp mem reg.gamma cp.le] with M pm ready' span'
  filter_upwards [ready',span',CycleMix.prices D w A,cast.eventually (Sync.budget xp
    (show 0 < 2*spread D A by positivity [spread_pos D A]) pm),
    cast.eventually ((tendsto_rpow_neg_atTop xp).eventually (gt_mem_nhds (half_pos B.hT)))]
    with n prep span price pay time D₀ Z small P hn f s
  have data := prep s.prior
  have h := span s.prior
  have tr := small data.setup data.date s.rank
  rw [←data.size] at tr price pay time
  rw [show -2*x = -(2*x) by ring] at pay
  have ch : CycleTimes.Choice B A w.p x y w.δ' (Sync.size g y) f :=
    ⟨xp,bz,by linarith [w.p.hlam_pos],u,CycleTimes.enough g (xp.trans xy) bz hu w.hu,
      by linarith [w.hd,w.hd'],time,tr,s.test⟩
  obtain ⟨Ω,inst,S,o,t,H⟩ := s.prior.data
  refine ⟨⟨data,hn,price,reg.positive,reg.small,reg.power,Ω,inst,S,o,t,_,H⟩,?_,?_⟩
  · intro G rank
    have n₁ : 1 ≤ P.N := by linarith [data.setup.n₃]
    rw [←data.size]
    exact Lag.integrated rank (Real.rpow_pos_of_pos P.hN _)
      (Real.rpow_le_rpow_of_exponent_le n₁ ch.bp.le)
      (by positivity [spread_pos D A]) (zero_le_one.trans pm) pay.1 pay.2
      (fun i => (data.setup.total_pos B A (f i) ⟨data.setup.h0 ▸ P.ht,le_rfl⟩).le)
      (fun i => CycleTimes.mono data.setup B A (f i)) (ch.small h) (ch.single G) (ch.caps h G)
  intro I e he
  unfold ringSet at he
  rw [←data.size] at he
  obtain ⟨off,eq,iso⟩ := ch.cyclic_edge h he
  exact ⟨off,(Lag.cyclic_info he).2,iso,eq⟩

end
end CoulombR12.WordBounds
