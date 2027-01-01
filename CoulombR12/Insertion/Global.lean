import CoulombR12.Insertion.Boundary

/-! The cutoff Z can be chosen before the graph strength. The smallness comparison enters only after the threshold in n. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Sync.size Scales.levels

variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {f : Sym2 (Fin n) → LocalEdge P} {D₁ Z₁ : ℝ} {b₁ : ℕ}
open CoulombR12.Passages.Graph (sums flags stamps)

theorem all_settings (w : Coordinates.Range) (ep : 0 < ε) :
    ∀ᶠ Z₁ : ℝ in atTop, ∀ D₁ : ℝ, 0 < D₁ →
      ∀ᶠ n : ℕ in atTop, ∀ A : Graph.Settings, 2*ε < A.ζ → Boundary w A D₁ Z₁ ε n := by
  filter_upwards [boundary_paper29 w.hk w.hd (w.hd'.trans w.hu) w.ha ep w.ar] with Z₁ q D₁ dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (q D₁ dp)] with n bd A ez B cal P H hn hc Λ d M s sel
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 < (n:ℝ) := by linarith
  let f := labels hn hc
  let v := sums B A f P.t₁
  have dt : P.t₁ ∈ Icc 0 P.t₁ := right_mem_Icc.mpr s.date.le
  have vp (j) : 0 < v j := s.setup.total_pos B A (f j) dt
  obtain ⟨_,X,rfl,pos,rk,sz,budget⟩ := sel
  obtain ⟨bound,touch⟩ := bd (flags B A.ψ f) (Real.rpow_pos_of_pos (by linarith) A.ζ)
    v vp (stamps B A hn f P.t₁) (fun _ _ => measureReal_nonneg)
    (fun j => s.setup.sum_stamps B A (f j) dt _) X pos rk sz budget
  have lim : ∑ e ∈ holes X.1.sub, v (embedEdge X.1.sub e) ≤ 2*(n:ℝ)^(2*ε-w.α) :=
    holes_sum np ez w.ha _ _ _ vp (fun e t => (touch e t).1)
      (fun j hj => (bound j hj).1.trans (bound j hj).2)
  refine ⟨?_,lim,?_⟩
  · intro j a
    by_cases m : ∀ x ∈ j, x ∈ X.1.sub.verts
    · have h := (touch j a).1 m
      apply ((min_le_iff.mp h).resolve_right
        (Real.rpow_lt_rpow_of_exponent_lt np (by linarith [w.ha])).not_ge).trans
      exact Real.rpow_le_rpow_of_exponent_le np.le (by linarith [w.ha])
    exact (touch j a).2 m
  intro I hI
  have lp := mul_nonneg A.ap.le (Real.log_pos np).le
  apply le_trans _ (mul_le_mul_of_nonneg_left lim lp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have a := Moments.amount_bound (r:=w) s (f (embedEdge X.1.sub e)) hI
  rw [s.size] at a
  exact a.trans (mul_le_mul_of_nonneg_left (s.setup.physical s.test _) lp)

end
end CoulombR12.Insertion

