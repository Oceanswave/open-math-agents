import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1
/-! Integer proof for the adjacent Farey reversal criterion. Credit: @Oceanswave. -/
namespace ReversedFareyArithmetic
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
theorem deficit_area {M i a b c d:ℕ} (det:b*c=a*d+1)
    (left:M*a < i*b) (right:(i+1)*d < M*c):
    b*d+b+d ≤ M:=by
  have du:d*(M*a+1) ≤ d*(i*b):=Nat.mul_le_mul_left _ left
  have bv:b*((i+1)*d+1) ≤ b*(M*c):=Nat.mul_le_mul_left _ right
  have equal:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [du,bv,equal]

theorem reversed_edge_area {n i:ℕ} (rev:reversedEdge n i):
    let b:=(vertex n i).2
    let d:=(vertex n (i+1)).2
    b*d+b+d ≤ 2^n:=
  deficit_area (oriented n i rev.1) rev.2.2.2.1 rev.2.2.2.2

end ReversedFareyArithmetic
open ReversedFareyArithmetic
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1.H3:=by
  let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  have eq (n i:ℕ): V n i=ReversedFareyArithmetic.vertex n i:=by
    induction n generalizing i with
    | zero=>rfl
    | succ n ih=>
      change (if i%2=0 then V n (i/2) else ((V n (i/2)).1+(V n (i/2+1)).1,(V n (i/2)).2+(V n (i/2+1)).2))=_
      rw [ReversedFareyArithmetic.vertex.eq_2];simp only [ih,ReversedFareyArithmetic.add]
  change ∀ n i:ℕ,(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → (V n i).2*(V n (i+1)).2+(V n i).2+(V n (i+1)).2 ≤ 2^n
  simp only [eq]
  exact fun _ _ w=>reversed_edge_area w
