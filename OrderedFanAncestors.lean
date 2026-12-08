import FirstReversalTriple
import FirstFanThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def orderedRow (k:ℕ):Prop:=∀ i j:ℕ,13*2^k ≤ i → i ≤ j → j ≤ 14*2^k →
    0<disp (5+k) i → 0<disp (5+k) j

theorem ordered_iff (k:ℕ):orderedRow k ↔ ∀ j,¬reversedEdge (5+k) j:=by
  constructor
  · intro ord j edge
    obtain ⟨⟨l,r⟩,pos,neg⟩:=seed_edge_signs.mp edge
    exact (ord j (j+1) l (by omega) (by omega) pos).not_gt neg
  · intro none i j low ij high pos
    by_contra no
    obtain ⟨k',lo,hi,up,down⟩:=adjacent_change (P:=fun t=>0<disp (5+k) t)
      (lt_of_le_of_ne ij (fun e=>no (e ▸ pos))) pos no
    have nz:=seed_disp_ne (k:=k) (j:=k'+1) (by omega) (by omega)
    exact none k' (seed_edge_signs.mpr ⟨⟨by omega,by omega⟩,up,lt_of_le_of_ne (le_of_not_gt down) nz⟩)

theorem first_ordered_fan (rev:reversedRow):∃ b h t:ℕ,∃s:Bool,inner b h ∧ 0<t ∧
    edgeAt b h s t ∧ ∀ r<b+1+t,orderedRow r:=by
  classical
  obtain ⟨n,i,v⟩:=integer_row_adjacent.mp rev
  obtain ⟨j,_,_,good⟩:=edge_at_all_depths v 5
  have ex:∃k:ℕ,∃j:ℕ,reversedEdge (5+k) j:=⟨n,j,Nat.add_comm n 5 ▸ good⟩
  obtain ⟨j,yes⟩:=Nat.find_spec ex
  obtain ⟨b,h,t,s,w,tp,eq,hit⟩:=older_anchor yes
  refine ⟨b,h,t,s,w,tp,hit,fun r lr=> (ordered_iff r).mpr ?_⟩
  intro j edge
  exact Nat.find_min ex (eq ▸ lr) ⟨j,edge⟩

theorem disp_promote (n j d:ℕ):disp (n+d) (2^d*j)=disp n j:=by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [pow_succ',Nat.mul_assoc,←Nat.add_assoc,even_disp,ih]

noncomputable def orient (s:Bool):ℝ:=if s then 1 else -1

theorem birth_side_positive {b h:ℕ} (w:inner b h) (s:Bool) (ord:orderedRow (b+1))
    (center:0<signedDisp b h s) {i:ℕ} (lo:13*2^(b+1) ≤ i) (hi:i ≤ 14*2^(b+1))
    (side:if s then anchor h ≤ i else i ≤ anchor h):0<orient s*disp (level b) i:=by
  cases s
  · simp only [orient,Bool.false_eq_true,if_false,neg_one_mul,neg_pos] at ⊢
    simp only [signedDisp,Bool.false_eq_true,if_false,neg_pos] at center
    have nz:=seed_disp_ne lo hi
    by_contra! bad
    have a:=ord i (anchor h) lo side w.2.le (lt_of_le_of_ne bad (Ne.symm nz))
    exact center.not_gt a
  · simp only [orient,if_true,one_mul]
    exact ord (anchor h) i w.1.le side hi (by simpa [signedDisp,level] using center)

noncomputable def relativeDen (b h r i:ℕ):ℝ:=(den r i:ℝ)/qden b h
noncomputable def relativeDet (b h r i:ℕ) (s:Bool):ℝ:=
    orient s*((vertex r i).1*(qden b h:ℝ)-(vertex (level b) (anchor h)).1*(den r i:ℝ))
noncomputable def relativeIndex (b h r i:ℕ) (s:Bool):ℝ:=
    orient s*((i:ℝ)/2^r*2^level b-anchor h)

theorem scaled_ancestor (b h r i:ℕ) (s:Bool):
    (den r i:ℝ)^2*(orient s*disp r i)=
    (relativeDen b h r i)^2*(z b h s+relativeIndex b h r i s*mass b h)-
      relativeDet b h r i s*relativeDen b h r i:=by
  have dp:(0:ℝ)<(vertex r i).2:=by exact_mod_cast positive r i
  have qp:(0:ℝ)<(vertex (level b) (anchor h)).2:=by exact_mod_cast positive (level b) (anchor h)
  cases s <;> unfold relativeDen relativeDet relativeIndex z mass signedDisp orient disp point qden den <;>
    simp only [Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] <;>
    field_simp [dp.ne',qp.ne'] <;> ring

#print axioms ordered_iff
#print axioms first_ordered_fan
#print axioms disp_promote
#print axioms birth_side_positive
#print axioms scaled_ancestor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

