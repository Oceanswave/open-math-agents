import SwapContextBlocks
import EventualPeakSwaps
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

def boxRow (s:Box):V:=(s.b,s.d)
theorem boxrow_act (s:Box) (w:Word):boxRow (w.act s)=rowWord (boxRow s) w:=by
  apply Prod.ext <;> simp [boxRow,Word.act,rowWord]

theorem homogeneous_swap (s:Box) {u:V} {z:ℝ} (xp:0<(u.1:ℝ)) (coord:(u.1:ℝ)*z=u.2):
    (productPair (boxRow s) u A B:ℝ)=(u.1:ℝ)^2*pairMass s z ∧
    (Q u:ℝ)=(u.1:ℝ)^2*energy 1 z:=by
  obtain ⟨a,b⟩:=u
  change (a:ℝ)*z=b at coord
  constructor
  · dsimp [productPair,pair,boxRow,applyWord,A,B,lbit,rbit,Word.merge,pairMass,leftMass,rightMass,mass]
    push_cast;rw [←coord];ring
  · dsimp [Q,energy];push_cast;rw [←coord];ring

def orderAt (s:Box) (u:V) (d:Bool):Prop:=
  if d then 4*(s.m:ℝ≥0)*Q u ≤ productPair (boxRow s) u A B
  else productPair (boxRow s) u A B ≤ 4*(s.m:ℝ≥0)*Q u

theorem homogeneous_conditions {x:ℝ} (sw:swapConditions x):
    ∃ N:ℕ,∀ n≥N,∀ u:V,0<(u.1:ℝ) → (u.1:ℝ)*tailAt x n=u.2 →
    bit x (n+1)=!(bit x n) → orderAt (cellAt x n) u (bit x n):=by
  obtain ⟨N,ok⟩:=sw
  refine ⟨N,?_⟩
  intro n late u xp chart diff
  let s:=cellAt x n
  let z:=tailAt x n
  have ⟨_,lo,hi⟩:=ok n late
  have ⟨mass_,eng⟩:=homogeneous_swap s xp chart
  have p:0≤(u.1:ℝ)^2:=sq_nonneg _
  cases bit_:bit x n with
  | false=>
    have h:=lo bit_ (by simpa [bit_] using diff)
    change pairMass s z ≤ 4*s.m*energy 1 z at h
    change (productPair (boxRow s) u A B) ≤ 4*(s.m:ℝ≥0)*Q u
    apply NNReal.coe_le_coe.mp
    push_cast;rw [mass_,eng]
    nlinarith only [mul_le_mul_of_nonneg_left h p]
  | true=>
    have h:=hi bit_ (by simpa [bit_] using diff)
    change 4*s.m*energy 1 z ≤ pairMass s z at h
    change 4*(s.m:ℝ≥0)*Q u ≤ productPair (boxRow s) u A B
    apply NNReal.coe_le_coe.mp
    push_cast;rw [mass_,eng]
    nlinarith only [mul_le_mul_of_nonneg_left h p]

theorem digits_join (s:ℕ→Bool) (n a b:ℕ):
    digitsMatrix s n (a+b)=(digitsMatrix s n a).merge (digitsMatrix s (n+a) b):=by
  induction b with
  | zero=>simp [digitsMatrix,unit_right]
  | succ b ih=>rw [Nat.add_succ,digitsMatrix,ih,digitsMatrix,assoc_word,Nat.add_assoc]

theorem digits_two (s:ℕ→Bool) (n:ℕ) (dif:s (n+1)=!(s n)):
    digitsMatrix s n 2=if s n then B else A:=by
  cases h:s n <;> simp [A,B,digitsMatrix,h,dif,unit_left]

theorem transport_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ):
    let w:=digitsMatrix (bit x) n k
    let z:=param (cellAt x (n+k)) x
    factor w z*param (cellAt x n) x=numer w z:=by
  let s:=cellAt x n
  let w:=digitsMatrix (bit x) n k
  let t:=cellAt x (n+k)
  have hit:w.act s=t:=matrix_fits un.1 n k
  have I:=fixed_interior hf un fx nd (n+k)
  have bp:0<t.b:=positive _ _
  have dp:0<t.d:=positive (n+k) (address x (n+k)+1)
  obtain ⟨zp,pos⟩:=param_at_point (s:=t) bp dp I.2.1 I.2.2
  have upper:x<(s.c:ℝ)/s.d:=(fixed_interior hf un fx nd n).2.2
  have dns:0<(s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  exact param_transport zp.le (by rw [hit];exact bp)
    (sub_pos.mpr (by simpa [mul_comm] using (lt_div_iff₀ dns).mp upper)) (by rw [hit];exact pos)

#print axioms homogeneous_conditions
#print axioms transport_chart
end
end MinkowskiSeparation.Swaps.Distortion

