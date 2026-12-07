import NineAtFanWitness
namespace MinkowskiSeparation.FareySlopes
open MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh

def inBand (s:Box) (K:ℝ):Prop:=K*s.m ≤ (s.b:ℝ)*s.d ∧ 9*((s.b:ℝ)*s.d) ≤ 10*K*s.m

private def near (x y:ℝ):Prop:=4*y ≤ 5*x ∧ 9*x ≤ 11*y

private theorem pair {x y M K:ℝ} (xp:0 < x)
    (base:K*M ≤ x*y ∧ 9*(x*y) ≤ 10*K*M)
    (next:K*(2*M) ≤ x*(x+y) ∧ 9*(x*(x+y)) ≤ 10*K*(2*M)):near x y:=by
  constructor
  · apply le_of_mul_le_mul_left (a:=x) _ xp
    nlinarith only [base.2,next.1]
  · apply le_of_mul_le_mul_left (a:=x) _ xp
    nlinarith only [base.1,next.2]

private theorem left_near {s:Box} {K:ℝ} (bp:0 < s.b) (a:inBand s K) (b:inBand s.left K):near s.b s.d:=by
  apply pair (by exact_mod_cast bp) a
  simpa only [inBand,Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using b

private theorem right_near {s:Box} {K:ℝ} (dp:0 < s.d) (a:inBand s K) (b:inBand s.right K):near s.d s.b:=by
  apply pair (by exact_mod_cast dp) (by simpa only [inBand,mul_comm (s.b:ℝ)] using a)
  simpa only [inBand,Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_comm (s.b:ℝ),mul_comm ((s.d:ℝ)+s.b)] using b

theorem three_level_oscillation {s t u:Box} (bp:0 < s.b) (dp:0 < s.d)
    (st:t=s.left ∨ t=s.right) (tu:u=t.left ∨ u=t.right) (K:ℝ):
    ¬(inBand s K ∧ inBand t K ∧ inBand u K):=by
  rintro ⟨a,b,c⟩
  have B:0 < (s.b:ℝ):=by exact_mod_cast bp
  have D:0 < (s.d:ℝ):=by exact_mod_cast dp
  rcases st with rfl|rfl
  · obtain ⟨h,g⟩:=left_near bp a b
    rcases tu with rfl|rfl
    · obtain ⟨v,_⟩:=left_near (s:=s.left) bp b c
      dsimp only [Box.left] at v;push_cast at v;linarith
    · obtain ⟨_,v⟩:=right_near (s:=s.left) (add_pos bp dp) b c
      dsimp only [Box.left] at v;push_cast at v;linarith
  · obtain ⟨h,g⟩:=right_near dp a b
    rcases tu with rfl|rfl
    · obtain ⟨_,v⟩:=left_near (s:=s.right) (add_pos bp dp) b c
      dsimp only [Box.right] at v;push_cast at v;linarith
    · obtain ⟨v,_⟩:=right_near (s:=s.right) dp b c
      dsimp only [Box.right] at v;push_cast at v;linarith

private theorem path_child (n:ℕ):path (n+1)=(path n).left ∨ path (n+1)=(path n).right:=by
  change (if _ then _ else _)=_ ∨ (if _ then _ else _)=_
  split <;> simp

private theorem large_area (n:ℕ):1*(path n).m ≤ ((path n).b:ℝ)*(path n).d:=by
  have sc:(path n).m=2^(16+n):=congrArg Box.m (shape n).1
  rw [one_mul,sc];exact_mod_cast product_large n

theorem canonical_peak_three (n:ℕ):∃ i:ℕ,i ≤ 2 ∧
    10*(path (n+i)).m < (9:ℕ)*(path (n+i)).b*(path (n+i)).d:=by
  by_contra! no
  have b (i:ℕ) (lo:i ≤ 2):inBand (path (n+i)) 1:=by
    refine ⟨large_area _,?_⟩
    have h:=no i lo
    rw [mul_assoc] at h
    norm_num only [mul_one];exact_mod_cast h
  have bp:0 < (path n).b:=by rw [(shape n).1];exact positive _ _
  have dp:0 < (path n).d:=by rw [(shape n).1];exact positive _ _
  exact three_level_oscillation bp dp (path_child n) (path_child (n+1)) 1 ⟨b 0 (by decide),b 1 (by decide),b 2 (by decide)⟩
#print axioms three_level_oscillation
#print axioms canonical_peak_three
end MinkowskiSeparation.FareySlopes


