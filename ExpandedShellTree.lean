import CandidateShellEvidence
namespace MinkowskiSeparation.ShellSearch
open MinkowskiLocalSlopes.Mesh
def Expanded (s:Box) := 27549*s.m ≤ 65536*(s.j+2) ∧ 65536*s.j ≤ 27550*s.m+65536 ∧
  s.a*s.m ≤ (s.j+2)*s.b ∧ s.j*s.d ≤ s.m*s.c+s.d
instance (s:Box):Decidable (Expanded s):=by unfold Expanded;infer_instance
private theorem parent_left {s:Box} (ord:s.a*s.d ≤ s.b*s.c) (pos:0 < s.b+s.d)
    (hit:Expanded s.left):Expanded s:=by
  obtain ⟨w,z,a,c⟩:=hit
  unfold Box.left at w z a c
  dsimp only at w z a c
  refine ⟨by omega,by omega,by nlinarith only [a],?_⟩
  have relaxed:s.j*(s.b+s.d) ≤ s.m*(s.a+s.c)+(s.b+s.d):=by nlinarith only [c]
  have pair:(s.a+s.c)*s.d ≤ s.c*(s.b+s.d):=by nlinarith only [ord]
  by_contra! bad
  nlinarith only [Nat.mul_le_mul_right s.d relaxed,Nat.mul_le_mul_left s.m pair,Nat.mul_lt_mul_of_pos_right bad pos]
private theorem parent_right {s:Box} (ord:s.a*s.d ≤ s.b*s.c) (pos:0 < s.b+s.d)
    (hit:Expanded s.right):Expanded s:=by
  obtain ⟨w,z,a,c⟩:=hit
  unfold Box.right at w z a c
  dsimp only at w z a c
  refine ⟨by omega,by omega,?_,by nlinarith only [c]⟩
  have relaxed:(s.a+s.c)*s.m ≤ (s.j+2)*(s.b+s.d):=by nlinarith only [a]
  have pair:s.a*(s.b+s.d) ≤ s.b*(s.a+s.c):=by nlinarith only [ord]
  by_contra! bad
  nlinarith only [Nat.mul_le_mul_right s.b relaxed,Nat.mul_le_mul_right s.m pair,Nat.mul_lt_mul_of_pos_right bad pos]

def next (rows:List Box):List Box := (rows.flatMap fun s=>[s.left,s.right]).filter fun s=>decide (Expanded s)
def layer : ℕ→List Box
  | 0=>[root]
  | n+1=>next (layer n)

theorem complete {n i:ℕ} (bound:i<2^n) (hit:Expanded (mesh n i)) : mesh n i∈layer n:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using bound
    subst i;simp [layer,mesh_zero]
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at bound;omega
    let s:=mesh n (i/2)
    have ord:s.a*s.d ≤ s.b*s.c:=by
      change (vertex n (i/2)).1*(vertex n (i/2+1)).2 ≤ (vertex n (i/2)).2*(vertex n (i/2+1)).1
      rw [oriented n (i/2) small];omega
    have pos:0 < s.b+s.d:=Nat.add_pos_left (positive n (i/2)) _
    have split:mesh (n+1) i=s.left ∨ mesh (n+1) i=s.right:=by
      by_cases even:i%2=0
      · left;calc
          mesh (n+1) i=mesh (n+1) (2*(i/2)):=congrArg _ (by omega)
          _=s.left:=mesh_left .. 
      · right;calc
          mesh (n+1) i=mesh (n+1) (2*(i/2)+1):=congrArg _ (by omega)
          _=s.right:=mesh_right ..
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨s,?_,?_⟩,decide_eq_true hit⟩
    · apply ih small
      rcases split with l|r
      · exact parent_left ord pos (l ▸ hit)
      · exact parent_right ord pos (r ▸ hit)
    · simpa using split

#print axioms complete
end MinkowskiSeparation.ShellSearch

