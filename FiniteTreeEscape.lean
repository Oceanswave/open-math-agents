import UniqueLiveJump
import BoundedPathReduction
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh

def VertexLaws (V:ℕ→ℕ→ℕ×ℕ) := ((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
      (∀ n i,V (n+1) (2*i)=V n i) ∧
      (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2)))

private theorem only_vertex {V:ℕ→ℕ→ℕ×ℕ} (h:VertexLaws V) (n i:ℕ) : V n i=vertex n i := by
  obtain ⟨zero,even,odd⟩:=h
  induction n generalizing i with
  | zero=>exact zero i
  | succ n ih=>
    by_cases bit : i%2=0
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j:=⟨i/2,by omega⟩
      rw [even,even_vertex,ih]
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j+1:=⟨i/2,by omega⟩
      rw [odd,odd_vertex,ih,ih];rfl

def EscapeAt (V:ℕ→ℕ→ℕ×ℕ) (K n:ℕ) := ∀ i:ℕ,i<2^n →
    (27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
     (V n i).1*2^n ≤ (i+1)*(V n i).2 ∧ i*(V n (i+1)).2 ≤ (V n (i+1)).1*2^n) →
    ∃ k:ℕ,k ≤ n ∧ let j:=i/2^(n-k)
      K*2^k < (max (V k j).2 (V k (j+1)).2)^2

theorem escape_at {s:Box} {n K:ℕ} (lock:Locked s) (scale:s.m=2^n)
    (exceeds:K*s.m<denMax s^2) {V:ℕ→ℕ→ℕ×ℕ} (h:VertexLaws V) : EscapeAt V K n := by
  have e : V=vertex:=by funext n i;exact only_vertex h n i
  subst V
  obtain ⟨same,unique⟩:=locked_depth lock scale
  rintro i hi ⟨l,r,L,R⟩
  have live : Live (mesh n i):=⟨⟨l,r⟩,L,R⟩
  have eq:=unique i hi live
  refine ⟨n,le_rfl,?_⟩
  simp only [Nat.sub_self,pow_zero,Nat.div_one]
  rw [eq]
  rw [scale] at exceeds
  change K*2^n<denMax (mesh n s.j)^2
  rw [←same];exact exceeds

theorem r12_exact : OMA.R_oeis_a048820_R1_H3_R12.H1 ↔ ∀ V:ℕ→ℕ→ℕ×ℕ,VertexLaws V → ∀ K:ℕ,∃ n:ℕ,EscapeAt V K n := Iff.rfl
end MinkowskiSeparation.CenterGrowth

