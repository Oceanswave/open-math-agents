import HeavyShellReduction
import EveryRunWord
import SmallDenRunFrequency

namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh
private theorem packed (rs:List ℕ) :
    rs.foldr (fun r (p:ℕ×ℕ)=>(p.2*2^r,p.1*2^r+(2^r-1))) (0,0)=(index false rs,index true rs):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp [List.foldr,ih,index]

private theorem filtered (rs:List ℕ) : (rs.filter (fun r=>4<r)).sum=long rs:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    by_cases le:r≤4
    · simp [le,not_lt.mpr le,long,ih]
    · simp [le,lt_of_not_ge le,long,ih]

private theorem unique_vertices {V:ℕ→ℕ→ℕ×ℕ} (h:((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2)))) (n i:ℕ) : V n i=vertex n i := by
  obtain ⟨zero,even,odd⟩:=h
  induction n generalizing i with
  | zero=>exact zero i
  | succ n ih=>
    by_cases bit : i%2=0
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j:=⟨i/2,by omega⟩
      rw [even,even_vertex,ih]
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j+1:=⟨i/2,by omega⟩
      rw [odd,odd_vertex,ih,ih];rfl


theorem heavy_shell_evidence : OMA.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1.H2:=by
  intro V law e large
  dsimp only
  intro i hi small
  have eq:V=vertex:=by funext n j;exact unique_vertices law n j
  subst V
  let n:=2*e
  obtain ⟨bit,rs,pos,len,code⟩:=represent n i hi
  have floor:=minimum rs bit pos
  rw [len,code] at floor
  have z:(den rs).2^2≤4*2^rs.sum:=by
    rw [len,←floor]
    have h:min (mesh n i).b (mesh n i).d < 2^(e+1):=small
    have upper:=(Nat.pow_le_pow_left h.le 2)
    have id:(2^e:ℕ)^2=2^n:=by rw [←pow_mul];congr 1;dsimp [n];omega
    rw [pow_succ 2 e,mul_pow,id] at upper
    omega
  have count:=explicit_threshold pos (by dsimp [n] at len;omega) z
  refine ⟨bit,rs,pos,len,?_,?_⟩
  · simp only [packed]
    cases bit <;> exact code
  · rw [filtered];dsimp only [n] at len;omega
end MinkowskiSeparation.RunGrowth
#print axioms MinkowskiSeparation.RunGrowth.heavy_shell_evidence
