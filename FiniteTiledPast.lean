import ReturnPastRows
import BalancedWindowFloor
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion
open MinkowskiLocalSlopes.Mesh Swap Set
open scoped NNReal
noncomputable section

theorem common_fixed_past {x:ℝ} (xp:0≤x) (T b d j:ℕ) {α:ℝ} {L:ℕ}
    (small:6<L) (lo:1≤6*α) (hi:6*α≤5)
    (legal:shortCounts α (zeroPrefix (fun t=>bit x (T+t))) L) (size:6*(j+1)≤d)
    {U D:Word} (uf:Floor 1 U) (df:Floor 1 D) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (v:LoopEigen (transposeLoop D))
    (ws:List Word) (tags:∀w∈ws,w=U ∨ w=D)
    (tile:digitsMatrix (bit x) (T+b) d=loopProduct ws):
    let l:=boxRow (cellAt x (T+b+d))
    ∃e:V,0<e.1 ∧ rowSlope e∈Icc (min u.ray v.ray) (max u.ray v.ray) ∧ cone (distortion j) e l:=by
  intro l
  let initial:V:=(1,u.ray.toNNReal)
  have ip:0 < initial.1:=zero_lt_one
  have start:rowSlope initial=u.ray:=by simp [rowSlope,initial,Real.coe_toNNReal _ u.pos.le]
  let W:=digitsMatrix (bit x) (T+b) d
  have fl:Floor (2^j) W:=by
    have f:=balanced_context_floor small lo hi legal b d j size
    rwa [digits_shift] at f
  have det:determinant W=1:=(digit_diagonals (bit x) (T+b) d).2.2
  have ap:0<W.a:=(Nat.two_pow_pos j).trans_le fl.1
  let r:=boxRow (cellAt x (T+b))
  have rp:0<r.1:=by change 0<((cellAt x (T+b)).b:ℝ≥0);exact_mod_cast positive (T+b) (address x (T+b))
  have act:rowWord r W=l:=by
    dsimp only [l,r]
    rw [←boxrow_act]
    exact congrArg boxRow (matrix_fits xp (T+b) d)
  refine ⟨rowWord initial W,row_head_pos ip ap,?_,?_⟩
  · change rowSlope (rowWord initial (digitsMatrix (bit x) (T+b) d))∈_
    rw [tile]
    exact tiled_row_preserved uf df ud dd u v ws tags initial ip (start ▸ ⟨min_le_left ..,le_max_left ..⟩)
  · rw [←act]
    exact common_row_context fl det ip rp

theorem product_between_boundaries {s:ℕ→Bool} {A:ℕ→ℕ} (inc:StrictMono A)
    {U D:Word} (step:∀i,digitsMatrix s (A i) (A (i+1)-A i)=U ∨ digitsMatrix s (A i) (A (i+1)-A i)=D)
    (i n:ℕ):∃ws:List Word,(∀w∈ws,w=U ∨ w=D) ∧ digitsMatrix s (A i) (A (i+n)-A i)=loopProduct ws:=by
  induction n generalizing i with
  | zero=>exact ⟨[],by simp,by simp [digitsMatrix,loopProduct]⟩
  | succ n ih=>
    obtain ⟨ws,tags,tail⟩:=ih (i+1)
    let q:=A (i+1)-A i
    let w:=digitsMatrix s (A i) q
    refine ⟨w::ws,fun v mem=>?_,?_⟩
    · rcases List.mem_cons.mp mem with rfl|h
      · exact step i
      · exact tags _ h
    · have hi:=inc (Nat.lt_succ_self i)
      have stop:=inc.monotone (show i+1 ≤ i+1+n by omega)
      have first:A i+q=A (i+1):=Nat.add_sub_of_le hi.le
      have shift:i+(n+1)=i+1+n:=by omega
      rw [shift,show A (i+1+n)-A i=q+(A (i+1+n)-A (i+1)) by dsimp[q];omega,digits_join,first,tail]
      rfl

#print axioms common_fixed_past
#print axioms product_between_boundaries
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

