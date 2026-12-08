import TangentReflection
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def weights : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then weights n (j/2) else add (weights n (j/2)) (weights n (j/2+1))

def combine (P Q w:Frac):Frac:=(w.1*P.1+w.2*Q.1,w.1*P.2+w.2*Q.2)

theorem vertex_coordinates (m i N j:ℕ) (fit:j≤2^N):vertex (m+N) (2^N*i+j)=
    combine (vertex m i) (vertex m (i+1)) (weights N j):=by
  induction N generalizing j with
  | zero=>
    have e:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp fit)
    rcases e with rfl|rfl <;> simp [weights,combine]
  | succ n ih=>
    let k:=j/2
    have lim:j≤2^n*2:=by simpa only [pow_succ] using fit
    have le:k≤2^n:=by dsimp [k];omega
    have adv:2^(n+1)*i=2*(2^n*i):=by ring
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have ix:j=2*k:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k) by omega,even_vertex,ih _ le]
      simp only [weights,if_pos even,k]
    · have ix:j=2*k+1:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k)+1 by omega,odd_vertex,
        show 2^n*i+k+1=2^n*i+(k+1) by omega,ih _ le,ih _ (by omega)]
      simp only [weights,if_neg (show j%2≠0 by omega),k,combine,add,Nat.add_mul]
      congr 1 <;> omega

def det (p q:Frac):ℤ:=(p.1:ℤ)*q.2-(p.2:ℤ)*q.1

theorem cross_displacement (P Q L R:Frac) (unit:P.2*Q.1=P.1*Q.2+1):
    ((combine P Q L).2:ℤ)*(combine P Q R).1-((combine P Q L).1:ℤ)*(combine P Q R).2=det L R:=by
  have eq:(P.2:ℤ)*Q.1=P.1*Q.2+1:=by exact_mod_cast unit
  simp only [combine,det,Nat.cast_add,Nat.cast_mul]
  linear_combination ((L.1:ℤ)*R.2-L.2*R.1)*eq

theorem point_coordinates {m i N l j:ℕ} (fit:i < 2^m) (hl:l≤2^N) (hj:j≤2^N):
    let U:=2^N*i; let a:=vertex (m+N) (U+l); let b:=vertex (m+N) (U+j)
    (point (m+N) (U+j)-point (m+N) (U+l))*(a.2*b.2:ℝ)=(det (weights N l) (weights N j):ℝ):=by
  dsimp only
  let a:=vertex (m+N) (2^N*i+l)
  let b:=vertex (m+N) (2^N*i+j)
  have ap:0 < (a.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+l)
  have bp:0 < (b.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+j)
  have h:=cross_displacement (vertex m i) (vertex m (i+1)) (weights N l) (weights N j) (oriented m i fit)
  rw [←vertex_coordinates _ _ _ _ hl,←vertex_coordinates _ _ _ _ hj] at h
  have hr:(a.2:ℝ)*b.1-(a.1:ℝ)*b.2=(det (weights N l) (weights N j):ℝ):=by exact_mod_cast h
  change ((b.1:ℝ)/b.2-(a.1:ℝ)/a.2)*(a.2*b.2)=_
  calc _=(a.2:ℝ)*b.1-(a.1:ℝ)*b.2:=by field_simp
       _ = _:=hr

#print axioms vertex_coordinates
#print axioms point_coordinates
end MinkowskiSeparation.MixedGrowth.Chords

