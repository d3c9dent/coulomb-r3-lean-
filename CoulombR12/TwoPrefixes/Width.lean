import CoulombR12.TwoPrefixes.Restrict

/-! Keep both complete weights and the explicit A₀ log² N factor, even for measurable subsets of a common main interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def widthPrice (B : VlasovBackground) (β : ℝ) (a : Constants B.T) (K : ℝ) :=
  K*(bulkTraceConst B β+1)/a.c * (1+2*(1+a.Θ)/a.c) / Real.sqrt a.low

theorem width_nonneg (B : VlasovBackground) (β : ℝ) (a : Constants B.T) (kp : 0 ≤ K) :
    0 ≤ widthPrice B β a K := by
  have := bulkTraceConst_pos B β
  unfold widthPrice
  positivity [a.cp,a.theta]

theorem width {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
    {Q : GroupSystem n} {f : LocalEdge Q} {a : Constants B.T}
    (sys : IsPhysicalSystem B S ω s Q)
    {U : SimpleGraph (Fin n)}
    (groups : ∀ W, IsUnionOfOneOrTwoStrongComponents U W →
      FormsBulkTestGroupOn B Q s (bulkKStar β) W)
    (hn : 3 ≤ n) (ap : 0 < A₀) (kp : 0 ≤ K) (h : Pulse a F) (eq : Q.N = P.N)
    (i : J ⊆ Icc 0 P.t₁) (j : J ⊆ Icc 0 Q.t₁) (w : Main a F J) :
    let x := P.totalWeight e.left e.right B.T A₀
    let y := Q.totalWeight f.left f.right B.T A₀
    (∫ t in J, (1+|t-F.tau|/F.h)*secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      widthPrice B β a K*A₀*(Real.log P.N)^2*Real.sqrt (x*y) := by
  intro x y
  rcases J.eq_empty_or_nonempty with z|ne
  · rw [z,setIntegral_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (width_nonneg B β a kp) ap.le) (sq_nonneg _))
      (Real.sqrt_nonneg _)
  obtain ⟨d,b,dn,db,hb,sub,main⟩ := enclose w i j ne
  have l := h.control
  have h₁ : b ≤ min Q.t₁ P.t₁ := by rwa [min_comm]
  have u := Encounters.widthmix sys hn ap kp groups f e F eq.symm (horizon l) dn db h₁
    a.theta l.theta (fun t ht => (main t ht).trans_eq l.lag.symm)
  rw [eq,l.lower,l.upper,l.phase,(coefficients l).1] at u
  refine (restrict (regular e F.h0 le_rfl) (regular f sys.2.2.1 le_rfl) P.hN kp F.h_pos
    db dn hb sub F.tau).trans (u.trans_eq ?_)
  unfold widthPrice Constants.low
  dsimp only [x,y]
  ring

end
end CoulombR12.TwoPrefixes
