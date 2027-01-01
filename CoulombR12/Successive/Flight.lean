import CoulombR12.Successive.Boundary

/-! Free comparison on each varying prefix at its own time. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child a₁ a₂ : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
variable {i₀ j₀ : Fin n} {z₁ : PhasePoint}
open Restore (residual individual Actual unpaid fieldAt fc rate rate_nn)

open scoped Interval

/-- Stability up to the prefix of the varying copy, with an arbitrary fixed
independent initial phase. No comparison trajectory needs a longer true prefix. -/
theorem flight (h : Actual B P) (pay : ∀ t ∈ Icc 0 P.t₁, ‖unpaid B P i₀ t‖ ≤ C)
    (z : PhasePoint) (ht : s ∈ Icc 0 P.t₁) :
    ‖history P s i₀ - B.Φ s z‖ ≤ (‖history P 0 i₀ - z‖ + C) * Real.exp (rate B) := by
  have z₀ : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,h.ph.nn⟩
  have cp := (norm_nonneg _).trans (pay 0 z₀)
  let a t := ‖history P t i₀ - B.Φ t z‖
  have sub : Icc 0 P.t₁ ⊆ Icc 0 B.T := Icc_subset_Icc_right h.stop
  have pv : ContinuousOn (P.v i₀) (Icc 0 P.t₁) := by rw [←h.ph.zero]; exact P.hv_cont _
  have ax := (Restoration.one_x h.ph i₀).sub ((B.hΦ_cont_pos z).mono sub)
  have av := pv.sub ((B.hΦ_cont_vel z).mono sub)
  have ca : ContinuousOn a (Icc 0 P.t₁) := (ax.prodMk av).norm
  have ac := rate_nn B
  have p : 0 ≤ ‖history P 0 i₀ - z‖ + C := by positivity
  have g : a s ≤ (‖history P 0 i₀ - z‖ + C) * Real.exp (rate B * |s-0|) := by
    refine rough_gronwall_unordered z₀ ac p ca ?_ _ ht
    intro t h₁
    have k := uIcc_subset_Icc z₀ h₁
    have j := uIoc_subset_uIcc.trans k
    have ok := ((ca.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set j).const_mul (rate B)
    let R := fun t => B.E t (B.Φ t z).1
    have fc₁ : ContinuousOn R (Icc 0 P.t₁) := B.hE_cont.comp
      (continuousOn_id.prodMk ((B.hΦ_cont_pos z).mono sub)) (fun _ hs => ⟨sub hs,trivial⟩)
    have ff := ((fc h.ph h.stop i₀).sub fc₁).mono k
    have cap {g : ℝ → R3} (cont : ContinuousOn g (uIcc 0 t))
        (sm : ∀ r, ‖g r‖ ≤ rate B * a r) :
        ‖∫ r in (0:ℝ)..t, g r‖ ≤ ∫ r in Set.uIoc 0 t, rate B * a r :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_mono_on (intervalIntegrable_iff.mp cont.intervalIntegrable.norm) ok
          measurableSet_uIoc (fun r _ => sm r))
    have ix : ‖P.x i₀ 0 - z.1‖ ≤ ‖history P 0 i₀ - z‖ := le_max_left ..
    have iv : ‖P.v i₀ 0 - z.2‖ ≤ ‖history P 0 i₀ - z‖ := le_max_right ..
    refine max_le ?_ ?_
    · have e := P.hx_int i₀ 0 (h.ph.zero.symm ▸ z₀) t (h.ph.zero.symm ▸ h₁)
      have u := cap (av.mono k) (fun r =>
        (show ‖P.v i₀ r - (B.Φ r z).2‖ ≤ a r from le_max_right ..).trans
          (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right B.hL0)))
      simp only [Pi.sub_apply] at u
      rw [intervalIntegral.integral_sub (pv.mono k).intervalIntegrable
        ((B.hΦ_cont_vel z).mono (k.trans sub)).intervalIntegrable,←e,← B.hΦ_ode_pos _ (sub h₁)] at u
      rw [sub_sub_sub_comm] at u
      change ‖P.x i₀ t-(B.Φ t z).1‖ ≤ _
      exact (norm_le_norm_sub_add _ (P.x i₀ 0-z.1)).trans ((add_le_add u ix).trans (by linarith only [cp]))
    have u := cap ff (fun r => (B.hE_lip_global _ _ _).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (show ‖P.x i₀ r-(B.Φ r z).1‖ ≤ a r from le_max_left ..) (norm_nonneg _) ac))
    simp only [Pi.sub_apply] at u
    rw [intervalIntegral.integral_sub ((fc h.ph h.stop i₀).mono k).intervalIntegrable
      (fc₁.mono k).intervalIntegrable] at u
    have eq : P.v i₀ t-(B.Φ t z).2 = P.v i₀ 0-z.2 + unpaid B P i₀ t +
        ((∫ r in (0:ℝ)..t, fieldAt B P i₀ r) - ∫ r in (0:ℝ)..t, R r) := by
      unfold unpaid R
      rw [← B.hΦ_ode_vel _ (sub h₁)]
      abel
    change ‖P.v i₀ t-(B.Φ t z).2‖ ≤ _
    rw [eq]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add iv (pay t h₁))) u)
  rw [sub_zero,abs_of_nonneg ht.1] at g
  exact g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right ac ((sub ht).2.trans B.hT_le_one))) p)

end
end CoulombR12.Successive
