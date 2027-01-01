import CoulombR12.NetDetails.Table

/-! Use precision c₀ L⁻² and the test-group bound R L², retaining the zero prefix. Constants precede the choice of γ. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.NetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def Sized (B : VlasovBackground) (K n : ℕ) (R s C D : ℝ) (k : ℕ) :=
  ∃ (M : ℕ) (F : Fin M → TestGroup k),
    (M:ℝ) ≤ Real.exp (D*(probeLog n)^2) ∧
    (∀ l, Probe B n K R s (F l).toGroupSystem) ∧
    ∀ P : GroupSystem k, Probe B n K R s P → ∀ i : Fin k, ∃ l,
      (∀ t ∈ Icc 0 s, ‖P.x i t-(F l).x i t‖ ≤ R/10) ∧
      ∀ t ∈ Icc 0 s, ‖P.v i t-(F l).v i t‖ ≤ C*R*(probeLog n)^2

theorem of_group {Q : TestGroup k}
    (h : k ≤ K)
    (e : IsNetGroup B.E B.L0 B.C0 B.Emax (R*(probeLog n)^2) (n:ℝ) s Q.cls Q) :
    Probe B n K R s Q.toGroupSystem := by
  obtain ⟨e₁,e₂,_,e₄,_,_,_,e₈,e₉⟩ := e
  refine ⟨h,e₁,Q.ht₀,e₂,fun j t _ => e₈ j t,fun j t _ => Q.hB_zero j t,e₉,?_,?_⟩
  · rw [←e₄]
    exact Q.hinit_xv
  rw [←e₄]
  exact fun i j h => Q.hinit_sep i j h.1 h.2

theorem by_size (B : VlasovBackground) (K : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ γ : ℝ, 0 < γ → γ < 1/20 →
      ∀ᶠ n : ℕ in atTop, ∀ R : ℝ,
        (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R → R ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ) →
        ∀ s ∈ Icc 0 B.T, ∀ k ≤ K, Sized B K n R s C D k := by
  obtain ⟨C,D,cp,dp,e⟩ := Detail.fine_grid (k_star:=K) B.E B.L0 B.C0 B.Emax B.hL0
    (zero_lt_one.trans_le B.hC0) B.hEmax B.hE_bound_global B.hE_lip_global
  let c := min (1/(10*C)) 1
  have p : 0 < c := by dsimp [c]; positivity
  have l : C*c ≤ 1/10 := probe_Cnet_mul_min_le C cp
  refine ⟨C,D*(1+c⁻¹),cp,by positivity,?_⟩
  intro γ gp g
  obtain ⟨N,z⟩ := probe_exists_N0_step3ScaleOK gp g c p (min_le_right ..)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with n nn ns
  intro R a b s st k hk
  obtain ⟨h,r,d,w⟩ := z n nn
  have u := w R a b
  have ln := zero_lt_one.trans_le h
  have rp := u.1
  have eq : c * (probeLog n)^(-2:ℝ) = c / (probeLog n)^2 := by
    rw [Real.rpow_neg ln.le,Real.rpow_two,div_eq_mul_inv]
  rw [eq] at r d
  obtain ⟨M,F,cap,mem,cov⟩ := e k hk n s _ (by exact_mod_cast ns) st.1
    (st.2.trans B.hT_le_one) u.2.2.2.2.1 u.2.2.2.2.2 _ r d
  refine ⟨M,F,cap.trans (Real.exp_le_exp.mpr ?_),fun l => of_group hk (mem l),?_⟩
  · change D*(probeLog n+(c/(probeLog n)^2)⁻¹) ≤ _
    rw [mul_assoc,inv_div,add_mul,one_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) dp.le
    · nlinarith
    exact le_of_eq (by ring)
  intro P ph i
  obtain ⟨Q,⟨_,m⟩,x,v⟩ := realize ph ns u st.2 i
  obtain ⟨j,_,a,b⟩ := cov Q.cls Q m
  refine ⟨j,fun t ht => ?_,fun t ht => ?_⟩
  · rw [←x]
    refine (a i t ht).trans ?_
    convert mul_le_mul_of_nonneg_right l rp.le using 1
    · field_simp
    ring
  rw [←v]
  exact (b i t ht).trans_eq (by rw [mul_assoc])

end
end CoulombR12.NetDetails
