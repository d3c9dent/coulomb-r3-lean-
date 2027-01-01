import CoulombR12.Measured.Start

/-! Central band after either orientation and the negative portion of its time window. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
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

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

/-- The original central band is measured before shear, including negative times. -/
lemma in_band (a : cal.Applies e) (l : 1 ≤ primary e) (qp : 0 < q₁)
    (q : q₁ ≤ e.initialScale) (mp : 0 ≤ M) (v : s ∈ Dates.band e M)
    (b : s ≤ P.t₁) :
    -(M * radius P.N q₁ / q₁) ≤ s ∧
    P.r e.left e.right (pin s) ≤ cal.C*(1+M) * radius P.N q₁ := by
  obtain ⟨f,t,_,c,_⟩ := a
  have sm := by_height t l qp q
  have e₁ : |s-f.tau| ≤ M*f.h := by
    rw [Angles.width_eq f t]
    exact v
  have e₂ : |pin s-f.tau| ≤ M*f.h := Moments.band_pin t v
  have u : pin s ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le b (f.htau.1.trans f.htau.2)⟩
  constructor
  · have h : M*f.h ≤ M*radius P.N q₁ / q₁ := by
      rw [Profile.h,←mul_div_assoc]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sm mp) f.hQ.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg mp (Marks.radius_pos P.hN qp).le) qp
          (q.trans_eq t.symm))
    linarith only [h,(abs_le.mp e₁).1,f.htau.1]
  have j : f.Q * |pin s-f.tau| ≤ M*f.p :=
    (mul_le_mul_of_nonneg_left e₂ f.hQ.le).trans_eq (by
      unfold Profile.h
      rw [mul_left_comm,mul_div_cancel₀ _ f.hQ.ne'])
  apply (f.spread _ f.htau _ u).trans
  rw [c,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cal.Cp.le
  rw [add_mul,one_mul]
  exact add_le_add sm (j.trans (mul_le_mul_of_nonneg_left sm mp))

theorem read_distance (ne : i₀ ≠ j₀) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (s : ℝ) :
    let e := labels hn hc s(i₀,j₀)
    ‖(history P s i₀ - history P s j₀).1‖ = P.r e.left e.right s := by
  let e := labels hn hc s(i₀,j₀)
  have a : s(e.left,e.right) = s(i₀,j₀) := labels_spec hn hc _ (by simpa using ne)
  change P.r i₀ j₀ s = P.r e.left e.right s
  rcases Sym2.eq_iff.mp a with u|u
  · rw [u.1,u.2]
  rw [u.1,u.2,P.r_symm]

end
end CoulombR12.Measured
