import CoulombR12.Insertion.Inputs

/-! Insert degree-two edges with the new minimal moment. Synchronized chords use the common forest route, free of all marks. -/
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
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

variable (u : Inputs T w cal A Λ k r M K d₀ H S t)

include u
theorem ordinary (mem : embedEdge H e ∈ H.edgeSet)
    (b₁ : b ≤ w.p.nu)
    (x : Ordering.cost B A H T.size T.l.one e ≤ P.N^b)
    (x' : Ordering.cost B A H T.size T.r.one e ≤ Q.N^b)
    (quiet : Twin.Calm L T.ha D e) (dyn : Dynamic D) (old : L.Bound T.ha D X)
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    {v : ℝ} (hr : |v| ≤ 1) (ok : (L.matrix T.ha (stage D (boost (T.term e)) v)).det ≠ 0)
    (y : L.Bound T.ha (stage D (boost (T.term e)) v) Y) :
    let K := 4*A.A*Real.log n*(n:ℝ)^b
    let m := 2*(n:ℝ)^(-w.σ)
    L.Cost T.ha (stage D (boost (T.term e)) v) (T.term e) (4*X*K) (32*X*K*m) Y := by
  intro K' m
  obtain ⟨k₀,q⟩ := (Moments.removed (a:=0) u.first u.second u.compare b₁
    (edge H T.size T.l.one e) (edge H T.size T.r.one e)).2.1 x x'
  have p₀ := Real.rpow_pos_of_pos T.l.positive (-w.σ)
  unfold regularAt Repeat.cost iInf at q
  obtain ⟨_,⟨c,rfl⟩,m₀⟩ := exists_lt_of_csInf_lt (range_nonempty _)
    (q.trans_lt (show (n:ℝ)^(-w.σ) < m by unfold m; linarith))
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk] at y ok ⊢
    exact Layout.ordinary_bill (quiet i j rfl) dyn old fit reg hr ok y (T.dominates _ _ (Twin.distinct mem))
      k₀ (c:=c) m₀.le (by unfold m; positivity)

theorem group_bill (hj : j < w.J)
    (wire : Wires T B A H F R L t)
    (time : ∀ e ∈ E, ∀ E', loopSet H.coe E' → e ∈ E' → spine F E' e → synchronized H S E' e)
    (l : Check L R (Ordering.price w B A k r H F T.size T.l.one) j Z (.group E))
    (l' : Check L R (Ordering.price w B A k r H F T.size T.r.one) j Z (.group E))
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.pile E) 0 (batch E.card (Scales.lo w r j) n) Y := by
  have single (e) (he : e ∈ E) :
      L.Cost T.ha D (T.term e) 0 (4*(n:ℝ)^(-3*Scales.lo w r j/2)) Y := by
    obtain ⟨C,c,f,h⟩ := l e he
    obtain ⟨C',c',f',_⟩ := l' e he
    have eq : C = C' := circuit_unique wire.ac c.mem c.loop f c'.mem c'.loop f'
    subst C'
    have s := time e he C c.loop c.mem f
    have lim := u.bounds _ u.first.index j hj
    rw [← u.first.data.size] at lim
    exact u.chord_bill y fit reg dyn (fun q hq =>
      wire.listed q (f q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
        (fun v => c.off u.first lim (Finset.mem_erase.mp hq).2 (wire.low q v))) c c' hj h s
  simpa only [Twin.pile,batch,Finset.sum_const,nsmul_eq_mul,mul_zero] using
    Layout.Cost.sum E T.term (fun _ => 0) (fun _ => 4*(n:ℝ)^(-3*Scales.lo w r j/2)) single

end
end CoulombR12.Insertion
