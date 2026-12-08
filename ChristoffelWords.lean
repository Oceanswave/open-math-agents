import ChristoffelCuts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

def digit (a m h:ℤ) : Bool:=decide (count a m (h+1)=count a m h)
def word (a:ℤ) (m:ℕ) : List Bool:=List.ofFn (fun i:Fin m=>digit a m i)

theorem word_get (a:ℤ) (m i:ℕ) (fit:i < (word a m).length) : (word a m)[i]=digit a m i:=by
  simp [word]

theorem lower_digit {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {i:ℤ} (hz:0≤ i) (fit:i < n) : digit (a+b) (m+n) i=digit b n i := by
  unfold digit
  rw [prefix_lower det mp np (show 0≤ i+1 by omega) (by omega),prefix_lower det mp np hz (by omega)]

theorem right_digit {a b m n:ℤ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n)
    {i:ℤ} (hz:0≤ i) (fit:i < m) : digit (a+b) (m+n) (n+i)=digit a m i := by
  unfold digit
  rw [show n+i+1=n+(i+1) by omega,prefix_right det mp np (show 0≤ i+1 by omega) (by omega),
    prefix_right det mp np hz fit.le]
  simp

theorem word_mediant {a b:ℤ} {m n:ℕ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n) :
    word (a+b) (m+n)=word b n++word a m := by
  apply List.ext_getElem
  · simp [word,Nat.add_comm]
  · intro i left right
    rw [word_get]
    rw [Nat.cast_add]
    by_cases old:i< n
    · rw [List.getElem_append_left (by simpa [word] using old),word_get]
      exact lower_digit det (by exact_mod_cast mp) (by exact_mod_cast np) (by positivity) (by exact_mod_cast old)
    · rw [List.getElem_append_right (by simpa [word] using (Nat.le_of_not_gt old)),word_get]
      simp only [word,List.length_ofFn]
      have inz:n≤ i:=by omega
      have end_:i< m+n:=by simpa [word] using left
      have c:((i-n:ℕ):ℤ)=(i:ℤ)-n:=by exact Nat.cast_sub inz
      conv_lhs => rw [show (i:ℤ)=n+((i-n:ℕ):ℤ) by omega]
      apply right_digit det (by exact_mod_cast mp) (by exact_mod_cast np) (by positivity)
      exact_mod_cast (show i-n< m by omega)

theorem central_increments {α:ℝ} (x:FareyBracket α) (irr:Irrational α)
    {P:ℕ→ℤ} (z:P 0=0) (proper:properBalanced α P (x.m+x.n))
    (bad:¬mechanicalPrefix α P (x.m+x.n)) {h:ℕ} (hp:0 < h) (hl:h+1 < x.m+x.n) :
    P (h+1)-P h=count (x.a+x.b) (x.m+x.n) (h+1)-count (x.a+x.b) (x.m+x.n) h := by
  let L:=x.m+x.n
  have eq (i:ℕ) (ip:0 < i) (cap:i < L) :
      ⌊(i:ℝ)*α⌋=count (x.a+x.b) (x.m+x.n) i:=by
    apply irrational_cut x.det (by exact_mod_cast x.mp) (by exact_mod_cast x.np)
      (by simpa using (sub_pos.mp x.up)) (by simpa using (sub_pos.mp x.down))
      (by exact_mod_cast ip) (by exact_mod_cast cap)
  have fi:=eq h hp (by dsimp[L];omega)
  have fj:=eq (h+1) (by omega) hl
  have e:((h+1:ℕ):ℤ)=h+1:=by push_cast;rfl
  rw [e] at fj
  have two:2≤ x.m+x.n:=by have:=x.mp;have:=x.np;omega
  rcases forbidden_prefixes z two proper bad with ⟨_,v⟩|⟨_,v⟩
  · rw [(v h hp (by omega)).1,(v (h+1) (by omega) hl).1,
      FareyBracket.ceil_floor_gap irr hp,FareyBracket.ceil_floor_gap irr (show 0 < h+1 by omega),fi,fj];ring
  · rw [(v h hp (by omega)).1,(v (h+1) (by omega) hl).1,fi,fj]

#print axioms word_mediant
#print axioms central_increments
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

