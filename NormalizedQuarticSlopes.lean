import ShortPairRows
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

private theorem zroot {n r:ℕ} (dv:n∣r^4+1) : (r:ZMod n)^4= -1:=by
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  linear_combination z

private theorem deroot {n r:ℕ} (zero:(r:ZMod n)^4= -1) : n∣r^4+1:=by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast;linear_combination zero

def sheets (a d:RootData) (c:ℕ) := fusion (den a) (den d) c [a.lift%(den a)] d.rs

private theorem include_sheet {a d:RootData} {c v:ℕ} (coeff:goodCoeff (den a) (den d) c=true)
    (valid:d.ok=true) (root:den d∣v^4+1) (first:v ≡ a.lift [MOD den a]) :
    v%(den a*den d)∈sheets a d c:=by
  obtain ⟨co,am,bm,an,bn⟩:=of_decide_eq_true coeff
  obtain h:=d.cover valid v root
  unfold sheets fusion
  apply List.mem_flatMap.mpr
  refine ⟨a.lift%(den a),by simp,List.mem_map.mpr ⟨v%(den d),h,?_⟩⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · have l:=(((Nat.mod_modEq a.lift (den a)).trans first.symm).mul am).add (bm.mul_left (v%(den d)))
    simpa using l
  · have l:=((an.mul_left (a.lift%(den a))).add ((Nat.mod_modEq v (den d)).mul bn))
    simpa using l

def Orbit4 {n:ℕ} (t w:ZMod n) := w=t ∨ w= -t ∨ w=t^3 ∨ w= -(t^3)

private theorem orbit_root {n:ℕ} {t w:ZMod n} (root:t^4= -1) (h:Orbit4 t w) : w^4= -1:=by
  have cube : (t^3)^4= -1:=by rw [←pow_mul,show 3*4=4*3 by decide,pow_mul,root];norm_num
  rcases h with e|e|e|e
  · rw [e];exact root
  · rw [e];simpa only [Even.neg_pow (n:=4) (by decide : Even (4:ℕ))] using root
  · rw [e];exact cube
  · rw [e];simpa only [Even.neg_pow (n:=4) (by decide : Even (4:ℕ))] using cube

theorem orbit_sheets {a d:RootData} {c t:ℕ} (ap:a.p.Prime) (an:a.p≠2) (ar:den a∣a.lift^4+1)
    (dp:d.p.Prime) (dv:d.ok=true) (coeff:goodCoeff (den a) (den d) c=true)
    (quartic:den a*den d∣t^4+1) : ∃ s∈sheets a d c,
    Orbit4 (t:ZMod (den a*den d)) s := by
  let M:=den a*den d
  have mp:0<M:=Nat.mul_pos (pow_pos ap.pos _) (pow_pos dp.pos _)
  let : NeZero M:=⟨mp.ne'⟩
  let project:ZMod M→+*ZMod (den a):=ZMod.castHom (dvd_mul_right _ _) _
  have rt:=zroot quartic
  have rtA:=zroot ((dvd_mul_right (den a) (den d)).trans quartic)
  have four:=PowerfulHensel.four_roots_prime_power ap an (by decide : 0<3) (zroot ar) rtA
  have find : ∃ z:ZMod M,Orbit4 (t:ZMod M) z ∧ project z=a.lift:=by
    rcases four with e|e|e|e
    · exact ⟨t,Or.inl rfl,by rw [map_natCast];exact e.symm⟩
    · exact ⟨-(t:ZMod M),Or.inr (Or.inl rfl),by rw [map_neg,map_natCast];exact e.symm⟩
    · exact ⟨(t:ZMod M)^3,Or.inr (Or.inr (Or.inl rfl)),by rw [map_pow,map_natCast];exact e.symm⟩
    · exact ⟨-((t:ZMod M)^3),Or.inr (Or.inr (Or.inr rfl)),by rw [map_neg,map_pow,map_natCast];exact e.symm⟩
  obtain ⟨z,orbit,pa⟩:=find
  have zc : (z.val:ZMod M)=z:=ZMod.natCast_zmod_val _
  have first : z.val ≡ a.lift [MOD den a]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [←map_natCast project,zc] <;> assumption
  have all : M∣z.val^4+1:=by
    apply deroot;rw [zc];exact orbit_root rt orbit
  have pick:=include_sheet coeff dv ((dvd_mul_left (den d) (den a)).trans all) first
  change z.val%M∈_ at pick
  rw [Nat.mod_eq_of_lt z.val_lt] at pick
  refine ⟨z.val,pick,?_⟩
  change Orbit4 (t:ZMod M) (z.val:ZMod M)
  rwa [zc]

private theorem line_equiv {M s u v:ℕ} : onLine M s u v=true ↔
    (u:ZMod M)=s*v ∨ (u:ZMod M)= -(s*v):=by
  unfold onLine
  rw [decide_eq_true_eq]
  constructor
  · rintro (l|r)
    · left;simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr l
    · right
      have z:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr r
      push_cast at z;linear_combination z
  · rintro (l|r)
    · left;exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using l)
    · right;apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast;linear_combination r

theorem orbit_parallel {M t s u v:ℕ} (rt:M∣t^4+1) (orb:Orbit4 (t:ZMod M) s)
    (line:onLine M s u v=true) : parallel M t (u,v)=true:=by
  change (onLine M t u v || onLine M t v u)=true
  rw [Bool.or_eq_true,line_equiv,line_equiv]
  obtain al:=line_equiv.mp line
  have root:=zroot rt
  have rot (e:(u:ZMod M)=t^3*v ∨ (u:ZMod M)= -(t^3*v)) :
      (v:ZMod M)=t*u ∨ (v:ZMod M)= -(t*u):=by
    rcases e with e|e
    · right;rw [e];linear_combination (v:ZMod M)*root
    · left;rw [e];linear_combination (v:ZMod M)*root
  rcases orb with e|e|e|e
  · left;simpa only [e] using al
  · left;rw [e,neg_mul,neg_neg,or_comm] at al;exact al
  · right;apply rot;simpa only [e] using al
  · right;apply rot;rw [e,neg_mul,neg_neg,or_comm] at al;exact al
#print axioms orbit_sheets
#print axioms orbit_parallel
end PowerfulEuclid.PrimeFactorBound.ShortPairs
