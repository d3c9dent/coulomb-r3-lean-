import CoulombR3.Section4.RatesAverage
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

variable {t s : ℝ} {i₀ j₀ : Fin n}


/-- Strong trajectory control with the original labelling. `full` includes
bounded variation and all the terms of (truebounds). -/
structure Good (B : ExtendedBackground) (C c ε : ℝ) (y : State n) : Prop where
  init : y ∈ safe 0
  full : ∃ P : GroupSystem n, IsOrbit B y B.T P ∧ ∀ i, bulkTrueBounds P B.T i C
  phase : ∀ t ∈ Icc 0 B.T, ∀ i, ‖run y t i‖ ≤ C
  apart : ∀ t ∈ Icc 0 B.T, ∀ i j, i ≠ j → c/n ≤ ‖diff (run y t) i j‖
  sup : ∀ i, ∀ t ∈ Icc 0 B.T, atTime B y i t ≤ error B y i
  strong : (∑ i, error B y i ^ 2) / n ≤ (n:ℝ)^(-1+ε)

theorem proposition_4_1_rates (S : Background.Solution a T) (ep : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ High S.extended (fun _ => Good S.extended C c ε) := by
  let B := S.extended
  obtain ⟨r,M₀,A,D,Z,ap,dp,_,hd,hg,v⟩ := stopped S ep
  obtain ⟨C,Cp,u⟩ := rows r B ap
  let l := TreeVolume.spanR B.toVlasovBackground r.β
  let c := TreeVolume.infR B.toVlasovBackground r.β
  refine ⟨max C l,c,Cp.trans_le (le_max_left ..),(TreeVolume.boundsR _ _).2,v.mono ?_⟩
  filter_upwards [u,TreeVolume.bounded r B ap,average (Z:=Z) (M₀:=M₀) (C:=C) r B ap dp hd hg]
    with n a₁ a₂ a₃ y h
  obtain ⟨P,hn,hc,o,p⟩ := h
  have g := a₁ y P o p.pref
  have m := a₂ P p.pref
  have b := a₃ y P hn hc o p g
  have tr := o.track hn ap
  have ff : y ∈ safe 0 := o.input ▸ (show Physical P from tr.toPhysical).initial
  refine ⟨ff,⟨P,o,fun i => ⟨(g.full i).1,(g.full i).2.trans (le_max_left ..)⟩⟩,?_,?_,g.sup,?_⟩
  · intro t ht i
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,ne⟩ := exists_ne i
    rw [realized o ht]
    exact (m i j ne.symm t (by rwa [o.finish])).root.trans (le_max_right ..)
  · intro t ht i j ne
    rw [realized o ht,← tr.size]
    exact (m i j ne t (by rwa [o.finish])).phase.1
  have np := zero_lt_one.trans_le tr.old
  rw [div_le_iff₀ np,← Real.rpow_add_one np.ne',show -1+ε+1=ε by ring]
  exact b

end
end CoulombR3.Section4.Rates
