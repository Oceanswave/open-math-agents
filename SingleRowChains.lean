import FareyOrbitChains
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem vertex_lift (n j d:ℕ):vertex (n+d) (2^d*j)=vertex n j:=by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,show 2^(d+1)*j=2*(2^d*j) by ring,even_vertex,ih]

theorem ordinate_lift (n j d:ℕ):(((2^d*j:ℕ):ℝ)/2^(n+d))=(j:ℝ)/2^n:=by
  push_cast
  rw [pow_add]
  field_simp

def tower (cs:List (ℕ×ℕ)):ℕ:=cs.foldr (fun g h=>max g.1 h) 0
def liftTo (h:ℕ) (g:ℕ×ℕ):ℕ×ℕ:=(h,2^(h-g.1)*g.2)

theorem lift_chain (up:Bool) (cs:List (ℕ×ℕ)) (h:ℕ) (depth:tower cs≤h) (x y:ℝ):
    chain up (cs.map (liftTo h)) x y ↔ chain up cs x y:=by
  induction cs generalizing x with
  | nil=>rfl
  | cons g cs ih=>
    rcases g with ⟨n,j⟩
    change max n (tower cs)≤h at depth
    obtain ⟨nd,cd⟩:=max_le_iff.mp depth
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le nd
    have node:point (n+d) (2^d*j)=point n j:=by unfold point;rw [vertex_lift]
    have bounds:2^d*j≤2^(n+d) ↔ j≤2^n:=by
      rw [pow_add,mul_comm (2^n)]
      exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos d)
    simp only [List.map_cons,liftTo,Nat.add_sub_cancel_left,chain,bounds,node,ordinate_lift,ih cd]

def rowList (h:ℕ) (cs:List ℕ):List (ℕ×ℕ):=cs.map (fun j=>(h,j))

theorem one_row_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool) (k:ℕ):
    before up ((f^[k]) x) y ↔ ∃h:ℕ,∃js:List ℕ,js.length=k ∧ chain up (rowList h js) x y:=by
  rw [orbit_chain_iff hf X Y]
  constructor
  · rintro ⟨cs,l,c⟩
    let h:=tower cs
    refine ⟨h,cs.map (fun g=>(liftTo h g).2),by simpa using l,?_⟩
    have valid:=(lift_chain up cs h (by rfl) x y).mpr c
    simp only [rowList,List.map_map,Function.comp_def]
    exact valid
  · rintro ⟨h,js,l,c⟩
    exact ⟨rowList h js,by simpa [rowList] using l,c⟩
#print axioms one_row_iff
end MinkowskiSeparation.LevelTest
