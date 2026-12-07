import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-! Exact primitive Gaussian charts and periodic quadratic-residue sieves exclude this interval of cofactors, using the descent of @wtho704. Credit: @Oceanswave. -/
/-! Several primitive Gaussian multipliers can have the same norm. This extends the Gaussian descent and grid test of @wtho704 to such cofactors. Credit: @Oceanswave. -/
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent OMA.R_mo_191889_R1_H3_R1.signed_coordinate OMA.R_mo_191889_R1_H3_R1.multiplier_primitive OMA.R_mo_191889_R1_H3_R1.not_four OMA.R_mo_191889_R1_H3_R1.prime_residue from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
open OMA.R_mo_191889_R1_H3_R1
def options (t : ℤ × ℤ) : List (ℤ × ℤ) := [(-t.1,t.2),(t.1,-t.2),(-t.1,-t.2),(t.1,t.2)]
def Exhaust (k h : ℕ) (ts : List (ℤ × ℤ)) : Prop :=
  ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
    e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
    ts.any (fun t => decide ((e^2-f^2,2*e*f)∈options t))=true
instance (k h : ℕ) (ts : List (ℤ × ℤ)) : Decidable (Exhaust k h ts) := by unfold Exhaust;infer_instance

theorem charts (k h : ℕ) (ts : List (ℤ × ℤ)) (pos : 0<k) (hp : 0<h) (bound : (k:ℤ)<(h:ℤ)^2) (forms : Exhaust k h ts)
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ t ∈ ts, ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-t.1)*(m^3-3*m*n^2)-t.2*(3*m^2*n-n^3) ∧
      Y^2=t.2*(m^3-3*m*n^2)-t.1*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := OMA.R_mo_191889_R1_H3_R1.powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  obtain ⟨⟨A,D⟩,mem,test⟩ := List.any_eq_true.mp (choices qr (OMA.R_mo_191889_R1_H3_R1.multiplier_primitive hc xx yy))
  refine ⟨(A,D),mem,?_⟩
  have candidates := of_decide_eq_true test
  simp only [options] at candidates
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

def Empty (B : ℕ) (A D : ℤ) : Prop :=
  ∀ {b : ℕ}, b≤B → b%2=1 → b%3≠0 → ∀ m n X Y : ℤ,
    m^2+n^2=(b:ℤ) → X.natAbs.Coprime Y.natAbs →
    X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
    Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → False

theorem empty_grid (B width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧ 2*(origin:ℤ)=48*(width:ℤ))
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    : Empty B A D := by
  intro b bound odd unit m n X Y bn xy ex ey
  obtain ⟨op,bo,omod,wide⟩ := dims
  have cs := residues odd unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj

theorem exclude (k B h : ℕ) (ts : List (ℤ × ℤ)) (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2)
    (forms : Exhaust k h ts) (none : ∀ t ∈ ts, Empty B t.1 t.2)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (OMA.R_mo_191889_R1_H3_R1.not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (OMA.R_mo_191889_R1_H3_R1.prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨t,mem,m,n,X,Y,bn,xy,ex,ey⟩ := charts k h ts dims.1 dims.2.1 dims.2.2 forms odd cop he
  exact none t mem bound (Nat.odd_iff.mp odd) unit m n X Y bn xy ex ey
end PowerfulCofactorCharts
/-! A single surviving lattice point in a modular sieve is excluded by its nonprimitive pair of square coordinates. The periodic sieve proof below adapts the earlier proof by @wtho704. -/
open private OMA.R_mo_191889_R1_H3_R1.extend_bits OMA.R_mo_191889_R1_H3_R1.sheet_bit OMA.R_mo_191889_R1_H3_R1.sparse_row_covers from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
theorem singleton_grid (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ)) (ec : ℤ×ℤ) (ei ej : ℕ)
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    let mask (c : ℤ×ℤ) (block : ℕ) := if c=ec ∧ ei/height=block then 1 <<< (width*(ei%height)+ej) else 0
    0<height → ej<width →
    (¬(F (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs.Coprime
      (G (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs) → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == mask c t)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane mask tall ejwidth bad good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := OMA.R_mo_191889_R1_H3_R1.sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply OMA.R_mo_191889_R1_H3_R1.extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := OMA.R_mo_191889_R1_H3_R1.sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      apply ih
      · simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  change (if c=ec ∧ ei/height=i/height then 1 <<< (width*(ei%height)+ej) else 0).testBit (width*r+j)=true at alive
  split at alive
  next witness =>
    obtain ⟨same,block⟩:=witness
    simp only [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at alive
    have col:=congrArg (fun z : ℕ => z%width) alive
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt ejwidth,Nat.mod_eq_of_lt hj] at col
    have bits : width*(ei%height)=width*r := by omega
    have rem : ei%height=r := Nat.eq_of_mul_eq_mul_left (by omega) bits
    have row : ei=i := by
      have ed:=Nat.mod_add_div ei height
      rw [block,rem] at ed
      exact ed.symm.trans split
    subst ec;subst ei;subst ej
    rw [←me,←ne,←ex,←ey,Int.natAbs_pow,Int.natAbs_pow] at bad
    exact bad ((cop.pow_left 2).pow_right 2)
  next => simp at alive
end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

def hasForm (ts : List (ℤ×ℤ)) (e f : ℤ) := ts.any fun t=>decide ((e^2-f^2,2*e*f)∈options t)

def rowsCover (k h : ℕ) (ts : List (ℤ×ℤ)) : Prop :=
  ∀ i : Fin (2*h+1), let e:=(i.val:ℤ)-h; let g:=Nat.sqrt (k-e.natAbs^2)
    e.natAbs^2+g^2=k → e.natAbs.Coprime g →
    hasForm ts e g=true ∧ hasForm ts e (-g)=true

instance (k h : ℕ) (ts : List (ℤ×ℤ)) : Decidable (rowsCover k h ts) := by unfold rowsCover;infer_instance

theorem exhaust_rows {k h : ℕ} {ts : List (ℤ×ℤ)} (all : rowsCover k h ts) : Exhaust k h ts := by
  intro i j
  let e:=(i.val:ℤ)-h
  let f:=(j.val:ℤ)-h
  change e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs → hasForm ts e f=true
  intro eq co
  have cast : (e.natAbs:ℤ)^2+(f.natAbs:ℤ)^2=k:=by simpa only [Int.natCast_natAbs,sq_abs] using eq
  have nat : e.natAbs^2+f.natAbs^2=k:=by exact_mod_cast cast
  have sub : k-e.natAbs^2=f.natAbs^2:=by omega
  have rows:=all i
  
  dsimp only at rows
  change (e.natAbs^2+_ = k → e.natAbs.Coprime _ → _) at rows
  rw [sub,show Nat.sqrt (f.natAbs^2)=f.natAbs by rw [pow_two,Nat.sqrt_eq]] at rows
  obtain ⟨pos,neg⟩:=rows nat co
  rcases le_or_gt 0 f with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using pos
  · simpa only [Int.natCast_natAbs,abs_of_neg hn,neg_neg] using neg

end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

theorem residue_eight {k : ℕ} (nz : k≠0) (allowed : ∀ p∈k.primeFactors,p%8=1) : k%8=1 := by
  have prod (xs : List ℕ) (allp : ∀ p∈xs,p%8=1) : xs.prod%8=1 := by
    induction xs with
    | nil=>decide
    | cons p ps ih=>rw [List.prod_cons,Nat.mul_mod,allp p (by simp),ih (fun a h=>allp a (by simp [h]))]
  have md:=prod k.primeFactorsList (fun p h=>allowed p (List.mem_toFinset.mpr h))
  rwa [Nat.prod_primeFactorsList nz] at md

def choices (base count : ℕ) (keys : List ℕ) (ws : Array ℕ) : Prop :=
  ∀ i : Fin count,let k:=8*(base+i.val)+1;let w:=ws[i.val]!;
    k∈keys ∨ (w.Prime ∧ w∣k ∧ w%8≠1)

theorem in_choices {base count k : ℕ} {keys : List ℕ} {ws : Array ℕ}
    (table : choices base count keys ws) (nz : k≠0) (lo : base≤k/8) (hi : k/8<base+count)
    (allowed : ∀ p∈k.primeFactors,p%8=1) : k∈keys := by
  let i : Fin count:=⟨k/8-base,by omega⟩
  have md:=residue_eight nz allowed
  have eq : 8*(base+i.val)+1=k:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with member|⟨prime,dv,bad⟩
  · exact member
  · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨prime,dv,nz⟩))).elim
end PowerfulCofactorCharts
open private OMA.R_mo_191889_R1_H3_R1.exclude_fixed_cofactor
  OMA.R_mo_191889_R1_H3_R1.cubic_classes OMA.R_mo_191889_R1_H3_R1.grid_sieve
  from OMAReductions.R_mo_191889_R1_H3_R1


namespace FusedCofactor30809Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1481788089 (-28359) 12040 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 1481788089 1604 38496 (-28359) 12040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28359) 12040 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x90289a08425c82010c61580408200102b15490188220828632816880840528d80c805060bc0008a190224003c8410802c20854dc200880214808000ca18a010aa0b0204438242211010000017418111d0084a8410828087c1920a200221248028829023045020091044113a3002c20089040ec14928246822136344000b346010900800256e0034040030586408c0ba10010700b34028005453120454a50c1700020900005091416487513c000808400100404206781a683808048c093080b098218624028ac00113d045282070038810102909ac20690840446004444009046206046803101158020d040000c24c20490d000c006802c5020483aa1084449804800a02008c031a695173a0202000a002462091000822416005603018084200a40128c80050286c8508cc942000108186042068082004840082601d1400200462a0a8848226018018069d431245047014220100440608080035e8084300807263a0800f1426411082a041022c00110b4641c05084ca2400200a19601a4100191901c4e0012080028980914084a011085094030000e0284d018205000c4586a64803048009010902008729022b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x188a000045c5080022022048048808104901304200a8a2080a021440305001601012049ca00010110808888400908012004300202600300128004800620003012860a818c00c0800000306088404002100018c58008034202184290282c80020015221148700050210842804903878000080403a58001242080800221002250081800c01100401401c9420a810500420230020a014054090110002200800331320e0106180001400000846184410048102810409000120822044008b4242001248200004860a008822810404898014a009500020023d008000000003564002400036000080003600012001356000000000805e2002000548029401c8901040a20880203090000209240061216880110220804000481040a0409004110c31080000940000c304038260660008022000442481501402820062021005040a82149401401004401800c08052200422000a082124000d2e010080000f0e04900a10842050007094422540020009a0a04a10c2021600800c18c000420010108830600000081801cc0a830a406000210009000a40060032020061002400848010888808440404029c902404034005060114202808228a80210640490400089009022022004851d10000288c008ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28359) 12040 1604 38496 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30809Form35

namespace FusedCofactor30809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1481788089) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30809^2) : False := by
  apply PowerfulCofactorCharts.exclude 30809 1481788089 176 [(-28359,12040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30809Form35.verified
end FusedCofactor30809

namespace FusedCofactor30817Form111
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1481531633 (-6175) 30192 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1481531633 1604 38496 (-6175) 30192 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6175) 30192 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6175) 30192 1604 38496 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30817Form111

namespace FusedCofactor30817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1481531633) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30817^2) : False := by
  apply PowerfulCofactorCharts.exclude 30817 1481531633 176 [(-6175,30192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30817Form111.verified
end FusedCofactor30817

namespace FusedCofactor30841Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1480762929 (-27641) 13680 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1480762929 1604 38496 (-27641) 13680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27641) 13680 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27641) 13680 1604 38496 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30841Form40

namespace FusedCofactor30841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1480762929) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30841^2) : False := by
  apply PowerfulCofactorCharts.exclude 30841 1480762929 176 [(-27641,13680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30841Form40.verified
end FusedCofactor30841

namespace FusedCofactor30881Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1479483970 (-30369) 5600 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1479483970 1604 38496 (-30369) 5600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30369) 5600 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30369) 5600 1604 38496 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30881Form16

namespace FusedCofactor30881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1479483970) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30881^2) : False := by
  apply PowerfulCofactorCharts.exclude 30881 1479483970 176 [(-30369,5600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30881Form16.verified
end FusedCofactor30881

namespace FusedCofactor30937Form101
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1477698059 (-10535) 29088 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 1477698059 1602 38448 (-10535) 29088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10535) 29088 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,6,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10535) 29088 1602 38448 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30937Form101

namespace FusedCofactor30937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1477698059) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30937^2) : False := by
  apply PowerfulCofactorCharts.exclude 30937 1477698059 176 [(-10535,29088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30937Form101.verified
end FusedCofactor30937

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table30721 : choices 3840 32 [30809,30817,30841,30881,30937] #[31,3,7,5,3,19,29,3,5,7,3,0,0,3,11,0,3,59,5,3,0,23,3,5,19,3,157,0,3,13,7,3] := by unfold choices; decide +kernel
theorem exclude30721to30977 {b k x y : ℕ} (lo : 30721≤k) (hi : k<30977) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table30721 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor30809.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30809^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1481788090^3*30809^2).trans z)) limit
  · apply FusedCofactor30817.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30817^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1481531634^3*30817^2).trans z)) limit
  · apply FusedCofactor30841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1480762930^3*30841^2).trans z)) limit
  · apply FusedCofactor30881.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30881^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1479483971^3*30881^2).trans z)) limit
  · apply FusedCofactor30937.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30937^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1477698060^3*30937^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor30977Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1476425703 (-30975) 352 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 1476425703 1602 38448 (-30975) 352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30975) 352 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30975) 352 1602 38448 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor30977Form1

namespace FusedCofactor30977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1476425703) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30977^2) : False := by
  apply PowerfulCofactorCharts.exclude 30977 1476425703 177 [(-30975,352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor30977Form1.verified
end FusedCofactor30977

namespace FusedCofactor31033Form53
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1474648998 (-25415) 17808 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1474648998 1602 38448 (-25415) 17808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-25415) 17808 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-25415) 17808 1602 38448 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31033Form53

namespace FusedCofactor31033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1474648998) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31033^2) : False := by
  apply PowerfulCofactorCharts.exclude 31033 1474648998 177 [(-25415,17808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31033Form53.verified
end FusedCofactor31033

namespace FusedCofactor31081Form84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1473130356 (-16969) 26040 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1473130356 1600 38400 (-16969) 26040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16969) 26040 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16969) 26040 1600 38400 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31081Form84

namespace FusedCofactor31081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1473130356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31081^2) : False := by
  apply PowerfulCofactorCharts.exclude 31081 1473130356 177 [(-16969,26040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31081Form84.verified
end FusedCofactor31081

namespace FusedCofactor31121Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1471867803 (-22671) 21320 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1471867803 1600 38400 (-22671) 21320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-22671) 21320 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,6,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x8852220103801c0a1a490027910310088b8ac0400226431441012a214c4012120185220a030452e0190401c000206823a4154580001903485e40341105001a01ce980602858992824888000441341002880007b11b40911040c2c1416111e02541251000600143204890a3198e2042ce4210044044020807738100003484280200908509e30038822148c02510021a8c1048c102480d0a0a005800ba7020400c1814270069c44033042841861800148242030488124224820c04920948024830420640600011782064058230044010a14b0c01178009000d424150421302a58a14013222543500c8008620020518002a4ca8c02e31401b0624200894269001821c046512d2802210045400ee0c110060620c0542908010c4123b0a103904280ae080264090c80208418d00c01845c379500004006000944900411082e30ac2125416421000604880d04010e222122090a0e16819802080c180001d311654428b1040007523092053023c009121f41080610321068813c50305808240100bb57004a8ab0011410090980cb9000410481484b24105048590864800a0ce8101110512901f0000a19a83a100194228c02e002250d22905020aa200873814840418048e04074222600208a81d008a0928850888209024080160a0440ac8631244481405c608489218b41108604c61000200008d82a8a10a880002023028164e0d4f805802016000134a05d0c000212c1065303a620107240800c1088042e04110ac0414081a04c0145604980000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-22671) 21320 1600 38400 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31121Form65

namespace FusedCofactor31121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1471867803) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31121^2) : False := by
  apply PowerfulCofactorCharts.exclude 31121 1471867803 177 [(-22671,21320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31121Form65.verified
end FusedCofactor31121

namespace FusedCofactor31153Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1470859707 (-15665) 26928 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1470859707 1598 38352 (-15665) 26928 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15665) 26928 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15665) 26928 1598 38352 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31153Form88

namespace FusedCofactor31153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1470859707) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31153^2) : False := by
  apply PowerfulCofactorCharts.exclude 31153 1470859707 177 [(-15665,26928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31153Form88.verified
end FusedCofactor31153

namespace FusedCofactor31177Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1470104766 (-27305) 15048 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 1470104766 1598 38352 (-27305) 15048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27305) 15048 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27305) 15048 1598 38352 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31177Form44

namespace FusedCofactor31177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1470104766) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31177^2) : False := by
  apply PowerfulCofactorCharts.exclude 31177 1470104766 177 [(-27305,15048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31177Form44.verified
end FusedCofactor31177

namespace FusedCofactor31193Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1469602011 (-21945) 22168 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 1469602011 1598 38352 (-21945) 22168 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21945) 22168 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,6,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21945) 22168 1598 38352 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31193Form68

namespace FusedCofactor31193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1469602011) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31193^2) : False := by
  apply PowerfulCofactorCharts.exclude 31193 1469602011 177 [(-21945,22168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31193Form68.verified
end FusedCofactor31193

namespace FusedCofactor31201Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1469350794 (-30751) 5280 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1469350794 1598 38352 (-30751) 5280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30751) 5280 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,6,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x82009021806b43150440540904778100a1208e410900062030e60a100126180218048040a940107183245258020414328610145942090327026a21080540018072c061013437074310a09400ac5809b3308680056c02c00018b1a404345c22409929402332865908c0489112000ac40244008914048003222420441828a235850d02015c9e8220100028130500100310c005381282040c80455000150885810282803b225114840669541a0305688e0269840e04342000831213200013401008210126020909444a0404081a4600c8410001c2421216c78007c24c010a21b04c92d2c081856116a16d60002081847a3462d0245437020351a24191000028c50068a0022b086c320001c6c28a09104a2474221a98b1c4008c03169022b007a3404d72880b4440e02993a0004a10002c2228121701ce8098e08403b0d39012606610a381ae23100300a4088280200a22434014523582302083904f6604500001181c180420005825041902104acf0199c0c01402048d00a0a26a8194685031420618064020b80802228808539cd12ba2a1210219103720a4801e6916432032c8a0040a40828100003e90e29d800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30751) 5280 1598 38352 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31201Form15

namespace FusedCofactor31201Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1469350794 (-30049) 8400 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1469350794 1598 38352 (-30049) 8400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30049) 8400 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x8080204824915380000402240019008a040847040348880420b021063a01900f010602588808000014814080040b00050000002002d02b002000008002002ac192840880a80090008800100888002800022000c7202487000a004a80302cac021081180853701012201447800890a49010882203808841102690000620040090801880400002180001cd4684510202020240021801055ec00090200000000619129c01004898411100004c00804400410108082090000238308840002c84a0806002008042008002c02818608ae20c4800000002022110109000000121200004400601800800c0300110000242400000048404422020000000091833a8830c0a01a0000021008020030086909a000108860e0000048208084041001100801900004c410c8900401ca40c3000000002048201bd50400c2001202020204510b15940000c200001008c0084801002300024b204410880e02208840492848800f1140224040765080c4084201a9a0600a900280070920261800220000a0008880400088004800e808810a4c1aa000000800002006a05a0020000005000681000814094000048088d2030407804c02e30420682100889601071081028004c001220100004e544920902008088ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x6280820a040848262c000b13b0c2a1010822680607784100a52813040903006a08102a9d80125210403405010602129605404aa380804e880940950938c4008068c84ab0272464220001000402000962e1049041a471285110126101640445408b061121b21037480e20410d06118182004370840023108a4c0004c408020303c400021801958a060000291440249828632a278000844dd602401200002e0098c0ac0501410324aa1050060c040880ca0800a001011b12a12008886428a0240060800420f87004044882d000819003004680a80a05020802685192083c44201625051245616901400311a1000a984000511518300a0102822e08dec24641c0500440af181278820180344352820800025220648d2010216600f0a8950a20b01540a1480040814910e000890091001490460683014040420cbf010880a24480004205802f290240205244600805a088002691714201084bc190a2ca04846005cca01930301a0038d104b30d08300095906110244b09701065250210db10e0a20814d304208200600a9800b140f4828004720a105030415040094c01730a20270182c10882109685cb040191d4e980c238200401308006208540c4ce9468480c7188006000400272010a219820038c00304c1544000128000715244c62094101aea64a006048190480188b41002c4001280910821c80451208d000245240ea2c103a40809248c00245610164088802947009888000e31024604e08408600844250003938c064409540280000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x1b0c881a1320a30c303c7007242c029468103b0f400ad4a0660010d501720881f241084418c165402944acc018d67005f1a000044d148045480080c240a8051bb820915842048481b31f120a69144400221c858233c391000a10008800c281007d1025114150008197d81c28ac000684420088230402812191062200008a32902d41018684e99a14d47400c2049200400b2082c484908020b6585895d0904004044412881604e4b8d86ac03f0c0914004271422100001c20c116003200080404aa880d03010a210c004820124043101a19aa9b100a888480b1818268d1e800c4846500020201640c1521911d02534980580900a064201040144e850314c479c28000840c405a44b200c7b3001460006a441210041416c03105930971001000132494700600a28182008658420400050a88a02e00480040ca8c53491481140491cc0e314014e0382810a10183a0926e068a120082243882e00220034c4d800055d025a800282601810002043d1b806042900808a0002d61802630110e448a00d2622202040289000068433a8a9018a9305000920460401825840d080904440482012a23225a380814423608120844a09c55c3640e0421a6028c5ab60040101c04041a02291000052104210149b0800eb1c0800c000820228d00319868961a1014251a705000090200019420041800844009d921500c2ce40914a80185ee0b90225011050888002418c04a880484832825010281be6800800c582118890050f220809109600800010d0008408d33004009009b08394708a8580a810a0e8000092200820890a80000b050430808294004c020d420e0ce009420408004008980212100060a0382a11004c60404408047ee9b8d68e94e26880),
      (73,35,5,3,0x1eb22c742790b8d135f,0x21498008003b5000d00102e698d000003880410c401040201b1641000040011507b0701444110806850800208524024014a6808a4804800e108000030e042150800aa2840a8000c84c4682508436015000408420404012002518864c0285503001400060240021260820441925054208010190200c442002952a4018020088800d0421083800704020322000111129300c2901061092080a0c40808e0510898440100c0110040841c801293103120401020c80a4200a520000348021016304441400891004444a01404c41022e80052250010600080900e18708901860204a802807a010a4c40300102808480245440c82120981410000a00112444131242000981042608081908102a014400e810840120080c11e02880008061081c321828000284261c224001200832004306000620528481061004b50090a4823080010181d0004c040381050885040e010190005c0c040008620928480569004304090a50230003061002608024001221c3210a0000a0c261c08430080008a03c41808024010840b8011402a04084c0808321040c80021246411124400280004140c824209811512009080a04006011928402f00a00a902030c048870c380480800304005225000ba2041190140291110044880141110634042009600002528021280982040102460464a4009c10810044018040110c88450388081182808248430404a18064a4444000226020107000e08421058008880200c012a54a00211180204c040082150524c1102083242001203000140060550a019308c520024010102108100054036108520b119098000a810a2a8008542103860000084380090092880b2940120125082000850b0084411140706f0544001000041346c020104011841008e0000058cb3a0400580056e000800c9420000000000000000000),
      (79,28,5,3,0x130b409e755186fd2f37,0x106212b16911802085108180b4040304650994c1a22111023240a10c0002c0094a08c530a0982810619098205054434d00034c0426018129000405430ab8200809041300080cd280224130e402605006842394011814b18029801c894902c9688400150052518002145c0474800592708010041c0009d1000a802a00298733151025804c45c28400006008498902cc0028a0120082d07b0c40020e0418813001818480011414158080b440982685e1100222a108800604818265e24368208b70604910410088204268a5058021017613008819ac11094a882004c9cc005f0c8c00002280001941ac15004020a89a08c0145a0c40052819010220a04ec28284cc8023c01309801424204409022419400010501a114005003180e232491080004012616241008650500120f242401058a0099a4006512a154d00f0300020035405812040a0c2410500808940894098e004410860a1000102a8246a6008ef1090804142060840194009960a0080190c6401a0424a08aa160800200880d12919820282051c6084804845950034d40150c201015048120048a40012049440ce9b013e422010290400125001858020c862216146500010810204b0cd006e2e0038706950500000135722a1a06c100910a0004040888000094112016671c2810894d01002210b8a416c08405008833011e0aa032a00529a0f22000b2803200624086c28304581280440018510620a00048d5208030508494004d1002c2b10c884c0144100840c9001e3108088024c001e46908101002a020293082085816000504288629190000d150008009000210e1c811c840714060010168041204c00810ca077041024b0a25cc6020c00010a414008982880143b8106c40110f1701b35000100c430008600080533102813480080670a8802d0214828612031880060a06a411001a588020008085403701010018042362046090a2912003002ea02010980c434000840dc57010a40853a1842640b000c1808ca10220141300000e1c61041f1028140408011087214302223448a1024100c180080249d018805022084a0a042400271036cf4bf618aae7902d0c8),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x501001800008444a444414046081d045a00281c5f8051082011010110031220210f8002400340024005918b027ba6001000016b419628800604f8914692480c09450500007000040621c144062a890a03322e200400841803400e0200aa92c0001008b940800000008020a0658001090842000000c02301024920483011541db072809500181c610d001694044899026d5db0590522420941208ac580002012044140801913085840848501044a000000040163505a0a8726b101d8541a018e8489308464111081088992cab0b12a8200020a4000021104007785f00fa610b630020240280114804800120864424002c0077465031428d21060004040a00a50202946005040c00186080010201300929000420048202820c800080811024c481003202c0180088010c418600008a8100834010490082007825000800340010019002a142241398424a3a180a000a4620980018002208a804c0865963a40914086b10701973d088023468010844068000108802464200020c12020e11810820022018066c2100040000884c010258455c00017d1a3141445005851000004800aa2a00104600602008002c581c202430320b051159058c8c2429802c89838920080a0100208c0281c804560f0200c528319087152a14018af01684d00588e5102139ca592a0098801a840000204a0408c22400011004100408920710240cd22604e0201a30949228382061a0004080022006c880982ad01414bea0082212c8c19009251221c51f2c0207298640154c1094a2338e590020a194830251040096886b12f0a4602643f001e5150033318100e912c230a94131100a21a82940c2001c2082080020501183d00e061a31843065185200c420c02004000000ca222447d64112031a840001000000801661acc50000268428002042a10088850018040a8010022824043a4910683424da0a0c4ec858283811089520c1090400901d000490c0400a0112011011042a140002080124040140400902260258208a062460d1af8218220ac2f0c02004c4987a78cf655040014425010540ea73028011498067308a104002080554032840001a15006010fa1428cc1929092028400421211020000041d0006600034040243aa317a00488501008b312605c205a424b468800d20202020708820302019031183011201ec0069c0a3800000000000000000000),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x16015811610200c024b202845002844520862c70042210021587c540384c1180200240e42280b90040c06430097704220020801203a4c0502a0092844d0a55406440000ea8411112888c2100248090408152c010b180291506005201160a3ac801a9100404545c20403a3082801089020d0084071081aa80128c423198888104b180c04144000c200c29402159091500540353912048040424861103031420002842b8c208580706284a0100264c19c800a40288128212c5a40007410a028244100a260c5801109514ee200050516422440022206846406740100842021d11090038a0800b0005834266100b662201004822568481050a4035230110808178c0381e0507810181088480410905c6106421010c4114006009ca1802094899044088960000002c00380b0fc2b3008014c4358604b008490028022b400094d02257404060223e06c03002008a1100e8143904080008b9cc606000a0d2910a4b92000402209042700511c218161100a20c0a3181000411a8900c13604000a0b6600aaa00a20002f013809a40400c0803189859860242000d084497860208e1d1703080800044206424284010588180581f10810488510240d06000705ec8080081080552091202558007c6290400009f01388120a0a0014a43b9c00210460190800482013470d8b2108204088102084268d87164020900084c031042001cee12940028282408e407c8000104a31f000d520244825500840800809bd07000305812045089040847c0d00c08d04010a12130211000080860745c3882030f491085800212030cd0c8c60081801012c80e407a00022802aa80336828001036418048ac4100040c62818228044340c21c4500721048220100024e92844a58280030319ce880008104e140b80442880200601b03e220301017522059480016a200a004908069030d61194008066a1f8680e001a000000348881104c8948200c29c803001441184042130431d0484100908840c040f0503c0e018f4080844062560128504090b52209004022336804332160d0006800828e0048445c20210804017301310b022200112213450500023b945484400d183228041120a02841700012d1a420a408a0128009cc19320040290a30700d08218ea10a00021460604430921010090244e560150054484d42014a1802180011410180c69040888cc62118a400aac0847010805820488400a0862e01021d151010044ac009ae283440250030544a00c68401a5408104809200421888a444410ab80001130155285910a4802a050192e0240082002210774806130181004e80a21381200200c4190e0151f0d420042210071a30825110a00510a0269201802043440d40340000000000000000000000),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x73818034346ab0890068380227c17020d0000b6403e40513405b0893b0c11636800409460127de084542ab081448808285b080840000441517130001d48a06db6010104951609c0a4050010108d582b0024800350e22c12554dd08302404640330520004c130b002a943131b960c51c8908a908680000000acf88454084858718a404027a084183188859e5165a800620842131440451101c0682050083226c000024820401016ccd02c16520d0242800802020c690503811608410c4e4c1456c291000102d2201391a2c02000710443222088069482c1e2b1ca0ab01440003404a08640c048e01e244054101040101132682205c3882400011436105000bfd0b0260c440810061aa650247e00340001540ac208280014848a58a36050101a0650750c5a8210673408230e03404a2601a8414a6406000c84406042e15302c416024004874e54520109051480008a28292c90033800a26504000c044800c28d5400650443001640290e219008200903840254a2828d1a4bf0482b582840cd089a2c026095c96003824400f3166c206108e080a2026801164101000ac19bae2083285ca03240220620a08c24036901ab023290a8271000083c0303a0192700008390193340204e0c00280009642888a02300b1050424c08000f58008550184048086c60a60024a00000861b219221062122101808c568b509009840000228608859883a1ce8034911005b554c0114a01a7221e0c8402070081078441908120e450001c0577280201640220000044cac2033495058a1006a04e5300108410b3045a19814f888468b1088f940cc2d106684108400653902b00428d054966021a191000002201340200a77501c000513824084c110f04080722010983c2272c02944019556d004449600b9c2e08cd0883022000010c8048568b51880c042242304224c26c30800002920032831b0809010c0550800d780008192105046806202888a1348000a0018390201664c04e08000724c02e0601e080006720a84a6206ac04b601218828230220126029d0a60823aec41a800404134400b20228083c843021b3467801120e00349d483201a2c8859810a0d6a0907e92c58a0a2952010e048020004c2384a013400611053001558a18009101800105322800e60049a4a0a28800094504841251539709001203411a06543210301109800301329410ac07229016038620816730420ad185705302c040503628d289084000a0821a815400016003f1a0532ac3004081118320685fa800504361440001208e1d0220b2644040104041501123c038901813082901600011406a8a9c6a3c1a094b0088222611007000201a2c4e40225a0400064a1b51419391841083440e0404b1820200800a1205825341a0599b404010209200001b2260805020b01c04451011464230823000ad3453cd088c60c1082f2010128c70d090815108f1a80000000b084a88489c51874ec64614aa0068641900025066013101206085d955241a2285600092006a0d58840400509281c8345490404036db02891c000647454110000108086d2a0808914086aa151083df24031481000b6344186e4886d01645013e013680005820741f2200e0b004886ab161600c0e70149d74b89f9867e474bae4a0),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0x10a06c414aac801034405020192010688006b084322a20002602024884400a28970880058aa0080040282d04808291c58c41a834891219082a222028001047194824460c06401e01410004cd2260282248212801414900248412c00500001100588290fe141ca4600107380180184400951099c9301a410100603010530002818a042500c092080845e2801008140921330402528692048100c011001324481d0203995108402020072432c124362c040a108340b0c0880e0a20a06040b000a0a61002a0983801402b12840020441391060c14c012a299880a210902220260ae03000c0093042948408432200484511c1480100cd0483400842050b2e221e00a2420081a8309c04421f186611850021026010140c00e09340884900c8c021a00030a48006c8041519c0000240be10a228102000f1205825c0820c290c2cc7000182140640613020802220860022a0eb2802904050960529420840844810300a4070456a4149000044816a0110814429010988101c480e0009482ca34e208c10109200145888a00420b48200042272772001020284c207840a8a06c02010c401810300c91c0000404a360c019910451100a802064006e826800d00020455804040ac821fca00130928082347420000c40068b11b0a420019016000a02500f30400701c504808002a122a4605101002408c4a17c42240851044020810592040418a2054c80b026440580294240070005e10062545471242600281000208052a600083405a03a2a4412060488040008528408c80320641422c783008bc1200002db86010014108100095494081d3650024900400023c2082082140901a852d900820ac24d720022240148007021460c0110831f1844008809480880110c7c60844018314203000940122200275921a820806da50ac0481420820821e2000000492005365c0814954800408c14004030eda0000241e88060b1a214130260098810a508001208903024112a2e02d016080022a5008200040a003212471515a30043d0007001214a00d0113206809950228c101024d040820110450812211f429188120040450312a242a000809051c070010678052028003404c00212868468b00118000217162080a48640029fc209a810100d51020015800b20bb00130200a804451044cc01836290100001c49806000c011840201b028a810f02192a020400277272210002096820002888d1400248404188239629a09480038091c0408c8404a154084402b4091000049412b51070128060409108108214a5034850104a00a6b82a2003082220082064301301420c000719a180a182081d20d02478002040a22843e81200001cc541009b00092860002c20189804908816483801814040320420050c4330c7c21101c860ac0802122803c223a685021080160905980400941c45109002261081094a1064809800603a8320222048422808c8a2a40194183044e411020010a46a01400e0c82a0043282800781030282283808818681608420101a361241a6127002020108454ce0205c09126400440180429024b0a5201066424814080400a3d10808248180521028c0a000650406030040412c0649cc805480110c00c00e704003129c343f84a08d004400005001a41092004941400a4209220a032251900041403c0130183112094c7104000a02222a084c2448960ac118d1c4a080905a0a01000812a8d00088748a2801108920203200022a261086b0008b0402480205011604009aa9411b02842c6e480f2cfaad57cd3c049d8c),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x4c780c01004d125569340080288092589dca20d28801002012283848000410c00c0122f101420468c220610411c041535044808808944daa008182380c02002c04402d4010c2022a80900188283140030c0898400d4cc422300480b81448508c86889409083042001402c42401baa1906a04502040e00242e110385146440000024523014000351041c808426650021232200471900001a07000200ac000b160818434724295244805013888282d08520242c14f00148957080402440320530828304a206560891030c03102c05e2880061ec30281008421888010a6a22201b0800e72100c18836a1002004a09d28033112205008402b008d4880a0c1804540108188600420e00649014305088028884901904ad20013008020a0244804708b98000819600931c1e91a08004010405a6040a801000e0125067080c05b0914a02802004a00846d80a820847219c800306100904806ce52800e002041238c0201982010748426804c90a0b4003128c3114040410b498550208091042c3111d82c02004520808002a8b02101824989024c08502906c04029491162840514802446382aa060050408a88137404c04020081601f4702501011032081201418a6a0028812001006e1ec60484042801e520508200108c06090e1088086a052d9664010282848082124408c1708024200800b02211170188840062102804e5000848d91040c1180001d5541340c114080a21604a0960c0148802900c807420008d0000531861011014082ad0088640404092c1002141021066428014289944248401180048520004103040a09a150060c7c1e8130028d4002000401015b85608095449a34e0048002230000180a06b0260021a34022c5210804828005ca28124918836150260030000800f500c128241700601202620021064080ac210b4f96016620008205c000480248210d18a282f08962100006b00104200640122a022854058120483aa041001840fc87008060a2141482c105000400a2140b118074980884380c48845180008058126c87300a120101412b061f020a10d036813918084a8e0026901021017010329850501840081c05503229013048040a0420820a464c010812e80890920a0b0500160560c105220c8318084cb023458001102086c60c10124120ab0080233011a40000c9018142562246012207b1024a82c00001044244021059f1000bad80a90020c8000052100b706851440419080010900a1230a2704004221240083484420c5010a8c0200040571022008010802345401fe58960018a001240002780300d4914600c1806a0480202100605a221408c1068040000e12500e0008474e0c714134161082090804602c40900830219041050003c2409c211502420084908e8000e020204d405c5802109f0a100038c421020000340c2128a4c080185439010c4001c4c4c2101046449c013101680080880171113312018f10878a24cc0041412011004c18e0126480413c20500a89124040014704e600004040d4202004a28040d180008800310723689401204803a1000418a0b1020023d0c04016108810801200c10e5a081800310302131208024c200ba02448000190a4404149301886102210b30068418ec0470404a102008890010a05281aa844aa6149b4a00040022c302a099050a4810d00008440d9b2a0088e0020421c002cc1058081102405001c204111121243c405105400a01050d060b8100c004508928b2212cc001647280c96008024014c212068088040028602930142306084e020029b50cc84420b0410446280191901450800802051848582200208408a80551b0000d216380e9115bd964257768fe396),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x400022200e84ae06001009303704c110298c36252015000918100016450002018452e40802e412404c500200244aa8080003a02f28141c82624c01500c4744001800120044a64085421c84008601a20a0012538921c151010412212004cc02d82118a2041c84b8000801808000194a0f207180452603000806008231121080085a528086882420980026440701b022044626000602625c710410209a502080008024240128c4a0420a9254c208004e8d2b808500a10328081000041050001a60a00488168028064e6212011048129222a00a0a09084c4aaa008ca1c830203009212004080a0832044040faa14a06008220010084d0d0061510480e2021c81810c408b71005440481849120000d22003828c43809200a110b8046006881304806a480a0c5c0013813700082400c34c408d0800027c40040082612809281014a130405a200021400118383581448099528040d12405504020810082d60726816000026c01b010402a8020e008028061089841010a593e0002d068031311085420040491a01444a88010028001a1890a1907038454500048941cec0404090002194448842090d1059446201800062028010235a1200291680804c125020210f90184808050a00c50686a48002686002041294010086810c480220088c800c0413409cca00d004704002208c3046500c5004222b3081ba500800e8280003052203855409806200408110c300009142800c2643c0060d00435102c71140c0018a2024c800405800060ac8200745008a0920481431140104a040180e061230b30520300825c866810291620040888008110404308002011211129a87e2a800c080240656430c28196000002e4020a108802484e418b011008a80518a8040854051840502900109a161834002045009166200a81049173116408114000092c404040ba870a20cc02004200254a024a00a69001ac041c21c0840041c50408888000251200478e1500302a200023a00032498d10e00281b328810c101340090080443112800142119014481d05001012959a0800093026000a22840ed10a0003512013039460404802a01c846412870488620003000883095508a5a00c810102e0c60422200229c00001040842280815343822d410210864a4004142d0208032a2420041003e302840cd00082589a02438048524120800a0850e01a2010bc84602548800048619400a8048c20681900104fc3042201014000092171c604a0109601020722201a8149290301cd800800204980d2a00914091e90048201202222901c810a014c001928298a0c0008180090100a414886204c88ae804d664040c14182040502c0431142041508641c2480006c444c10000a09c0046250c4024e90508222c304c1208418810980004988482e8486000c9082040063208a105a0a824e0050cd00008a2110818050e10086208208c00222d1417046000110042005c4419c2c5430060c15280e80b8802592401000040044901c06c3220830c8904802019000108284062900340b57490180100101d01d106258e0805800024648882110780d024ba2008001500a181a524200080d0428e0120424d00825c813084006e008200804818a418101c8620ca200d008067040f12ea0400080194140215080415428441b0d22020000a4010c04441c22086806009164019010a0404485010040ad964082b421314c06005c0194111000400ac393001508610c0d6112412000226404800084060e01002789620708c01918a4001a50c410120082e011313842160840e8022094082821110000b4104052422e1702912908c3f000a4c40020c188a1000444cc3a984008a84000011094100004683011e5c201004406046290120d20024a88000190125b88225918c41082908020198011500210407140b425844001232014182cb09014810b0080420230e0a2806e38047c2080406040000a001a80440022a56010114070632414a587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x2188c4008041108001910f01c05c8552045c00012c400494149a00480c085202b26240444900000304001622a04400042a2550094029229002040085588d00a08008444b340a04141047118c848e00412400000cac8810808418313300121074590ca92042406242050010094150e160102d00102800410ac08011844088800f0e1f825812012000081324022070a3983806a0880400418400000184c1880186388140e50d000440230c031102c3c41c20260e51882a000040078258004a60408a83082400c08582140100c34180021038300850450307012406ce8102c010401d040400b8490c48099e009220a1024444a15400810602d18480d85020b040020902e00015050240802018380c289202e0602442400064028c2626042121400000000600002a8c5929e484a9206210560408f90a910c080011091c40512810042d0218a8511800040924cb04102044021504082290013009129c809c02620402001195c3004248823948010c0100000ea100800110082017c0052415c023e520000105e502002c40a020018016960604d00066b26002100821c85404020092214804050092214558409061440850028469250404003b282141981ac4240011a408040ca203a0188804460003141080e010810901209201180196804a0448425212a4cc08024045000009220c0400f1914011c012c20e02906082414490209900104002990038071912265d801000169420620003915510006012c98910048885019a100220014a00201a511023706c18068104a48041081300a201ba02980504184402490082010095c71085128002511cc80420c190108300c410020068c20040998262414003918107001408806c0b00240a0104110098d5109f02a020820a0003720012440008e02118008b335ae0001630100c50c2000580001410113a19e0040042588430108c22402c8a2480358280c2c0900180026a71002540c122a8001299004037002125465110808091007282310820615307348010080a8108c18840a80804009670654302084620a7004480808445315242007601004ca4000aa241815200472b2000c00481a180a0d60092289a0122188406108d21001003cc2e4404100000d0002185180406340003ad6668800c4203880011240027600128208202a07c84558c80441040201200681b008814007040c4e001412320cc8100218b0020041180628404c18210099c452000a4508461d4804020804920110c10500ca0aec0228064084100929040b00c1b076204452c020029400220042cc05088900448c9a40300045544e000230214b4000400dd32244c7006004ca00104004c82049141208344a03821a401c40144c780101820480000510120081992a4252109102900b4c00c402482404840840380841460003110088c02e02298140812c4001211ac0cc1420a6e001010524b10a00508114304810d5042248050100942248020101509ca0804200326b30005903034b400800202811a002053d040000253e201d4125001f402080440008042b80000401840094e2089210061d4c400201023201c809ca448064004a2081054201102041069924810200c450a8c205a10040a45011c484400081844a84f881035042302429093ca4d18aa00003000000001424210323218a013000121120303a0248a180e0c0200812050540013a04820010682050d8090c5a03040801542911120428224803cc80918490e8010105c010401a040b99012407060510508060e042000c16180401420d08180120860a8810b29000d20f00100002a08c53832021c11e1a044601862011000585181408e30c008c190c0000010c110100882b00e0ce2870220126408000240240d20fc387800888110c00081a841000a04005a04034385614804005021230121024a984d1604240066460c108084089a980008124100389098c4710414102816291108008280588d5080102004a24a014805522a10001102a23400106000004911012326a025081809802c941490011a40001d1025509901c07844c000844100801188c23752639f4e85b003685cbe7192ba),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x900aeac1d01801000228e88420049040001317313e207448025000081d1080980901480341003aa4082292400e880820004348c5414041750510200e132f90225200084004930056c840900012f22218402046122044e9b105440090844088042b8008438c20281d9810881009008a88840a11c204001100b2d44a510604500648c2010000350841411d70c28140408a881276030b19001610801102064714b00c001240080a00c3174422030938201012d10402c84150a0240c1d107160400c4626a000106202a440300991031a47010004992024215094012081102076707020488309860602009280c1580242b024229328c85c230884800a00484880244094abb90001290440a002027000250c109c0180a8ca8028022144c61021da050154403003048240c8242284a09011109a00c125450081c0048d3231000301481c90c22402488308050425406611402816808a88c06a3410c102805490003020852c862981800940126970090088c0226008d8310806200904220a00b3a400012c081e025e6240054045800e12d10193c4a290000021c68011020380a3190e84008140001870e0c200f014080052e51823a82050180200818403004eca1ac40a80430018202f04200138a005070412cc800c0430016810d8a500070803228012491c4104a0580806410c1a74408200a1093041413214100c74092160101094142321025000408308c90c9c0324840818443311515240020a804000b924a01824b4240b102110c0122029266014026010560200d808380118041698031821009e90e0100c0502c00102d459200648006c6406250002402051808ec32810a10950a6010138049308984880406040b84820930c405162120a4510200a9400882410bc61c129424208000348218000a4405430a0a20c01801fc40a1081c8100224408e21046422252452046945410a00940023205080e21c882591014402c016006009922850130544390008804201322a17401a258b905020d00020306c000243004200a102e54a907814044000dc052080181652016240102287a3080002104c0c41017690f80210114412020800411c8810085da001047f0507f104002dd0804089c4100082024114404200f84b7404118190420000862f0a20401234025340c0082501d800110140f04a953a0428021006120001b06020005820504e8d22c01742a2640210088004e115064050a24c803003401a0114044d2089c23808502620014802841514b1025125222131042388112200409c0842811fc00c0182282861501128000c20960000821214a41c31e8412088014a80204512824234501186482090e81030100890c8864900e404032854842840a61b880c5020120005230131b000930024d15a04001a05018040384bc80420c600cb4100c400e080d8020350403201403324a022401844204681216920c02924e800100a8200125454466110c081092601c984988608100052042621414840403424817180414264141064842802081172c184130080d0290411c492400a260087000528d840b400610180099a4107050028e4002107a020c006100a811ac29b9006010c080200c05020ae20c53a500081407802183870c0001408010b84c6280e0204400b1c2000004a291e4c045a43800d1015001233d203c081a400012e68028221048023008460d88032201888048074b24014800c0ca309a50820600049500a04184162b0188a880b40a01443301521050086089201221849c094060004626589001c080515241802c8444048290a212098120906006011540502dc204319142200a00a98a80c01c841852000720200281104a40004eea9481120089090028009088621d098a64a21206a1200d4180a480203030c8608902070737020440824014854212024c900040712c6044c8060112a023040002b23118010347045c181202854109a01045a404020e48602211746180280801240018069471302044008434004c6860372408a8810140a1875c41410856000040218930051030452915a68044001021c4281088a880480408840cdc0a0218e10800ea100881108480115046cb9102243102010c2227a400048109b5006490010800252204fa64380204505741014151896100020808b80124a20812ae0041600940480c80845c080005200917023e4674640001049002108b8a2000400c05c1aba80480000000000000000000000000000),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x60c028021c4a804a4241318861b200021c02580086c0a0240b50b2c640001040402340018444540010447240ef08300c0172888433c2280a4814500044800c0270284b8404a012000e0883418220028010800c0d1a8208016a3a90301390002210008503204202a09a5a2900610a08720821158c48c040100d0d7004046800c8500441a602d201340462ad4000050004152a04603047c810a012460001062200a2922542f80810440086c260210440008b2242a220d002d101c6e084004005c0f204a54246040082409842031200a60421a208a2423180050e0090260024042401040247110ae18c848091051c101584006884298b91405810485a2010001c402226284348a022c10a020040a348d2c811080a123229cc140004510c800108109081580015508c82130a964802200090231104c6081a14000500901f524448c0002b40cc104f091604202134400408084404610e2c131a0457408048090018aa00a49101b440021014500e40d0022880c045ac0e3a04640c04005900000c001a81288001daa0681c51204806401170025d0420b04c1310069096001021c180c84100f81ae42300002800031024140018842b440420c0460e1004070940b80104002d44800c0a401396c30020aa10a438200920102084901d81a900c40800442411171881a045811d21018098891148b000801c6048b2064140c54101a4244464840805002c40b105128084000352380084260416044018053242cc20c9410544840021851004601d2da11000f92c50c80101004808c4812c2504044030112a001096060c2628003416628301206821024182c02331ca082001131320201152241003906024a141023890c0a200884100040d8101209050be88c2088c14e274b0a0028408422010002a82c03a9060d08a000806451200d2d8090011ce0284049890901400080044189286409280e20048189a881034010874047081c232017620140148243401024400c10800014244c400884c90412b08016d9050d2200401101164800061c0cc340998000c0e484028500810114cf0805405440c002146d060200990c032655030940222500a2001ec488186404820000b594130800800142c842e500b50005910602801839580000e31d1209a0400458012510916225800e0002b81a004400003c3095203c000504012210000554281c45609040844800c4a41412c00cb10200916102910080a016a4090044d101a80308d802d801900810040c40442d60858288028456208010092a08a2c5390104200220180002d100108904540a012ce905146442108649005e8a400a261840029080e4204412207406000a90401cd90470022400808b01084b883018115a14060a1010c20480082e288780002c65842804848612383104a4d008800680889509400050080000050f24081812ae04ac8b04146380c1032909418c0922040201900050081411cb3604320403108004c10900a000d190405e00008c2920c1628380310d941e200099440000438c04a02881288d0c110090a1110b8c238a20084814004001103ca88802022120b50922053642055612c583100d2680209800900081820882000a91392150441c07c2050680028070a032104440288018a4b162016802f0c80c01000308040025168046c28c2038680bc62042102041001c086d082888a00e3c5006010590890c4a10000140e00060823019904841203a02085690020040128c082408a00a257410b171104c404820060c0188122aa203028534020a000804800426c00993a20134287314040700912560415904500462220066814401401844c01688005c241482190448a0d4cc1821400798268e400208040008b180a88002002991a0224446000a44289505400244010081841e06182610a09094000048048a42acc02145a0098a6142041844288540480201ac801484bc460482006870300204540006222c1c0d48021520c078c000195160c0801102801920208230060b0421120a028992094016868208008019226903050108a28e0c010806002800c1b80010034104b804a4db10051040e00a810282903880121b4b0024209da6019218212080080c00ac808008000d0887c3ac030000cc8110888480802d41404202083019658908500a440a0d0280006831a1cd980168024880040001ba845130941420518000041c40da4a40e1900086406000001547298e0c8072880048010606683208404080d82a0ab0d80402288c0000009b084d04a10064006890b0d1031000210808000f91752c0820160a7411940000808a054058358000820680902480a8612a180389814a323a041a314040c194000005402a8028200082c7a1030ad018020820a06c042624191040005588888023100b808098e112504c104c6a48040010848500050618841823800403832c08002501064908b112b4249120883a2081c85104000808021800449092880c000e6200116c4302803e012010200082c050b519834009a3168080459480229cb002048a1022030001a3204010880e118211345004000d7c0246212391c86a0c0008108024104461026704e084931814002c44310000288840809c800220004d3292a208108c0c90712129d2280008851894010063480001c101026030a40b41841000231d46044350028c2410000984421009415b080f854322480181001ac2ca095180a94000111a580a0a00148034470000d18426004069000a04080c8e70089004a106740c0c8cc0210402214153000181ac034880aa100500402384a08a048067404486068d5f663be69680e8fe96982399054e8),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x115405f802063801040486d4075802a81a6060091040000b0001016118004c20755415941052410cc12692020a21880245e36283032149840088e5257171500802211800094050d1260881202904095bc79a8844848014c800010291003800052c34461008322378e5a41a82ec580100044480100910004201320040640090cb2247020418c21231616818c40251028550184d602026cacc40020262002100042140c011393580a481c009030086ac10581503e10d0947a4086105091001ad028807062a2464780214502284856860505121313d080992000528001800408094284211003e21c01a140240805107834d08164c14863c021f4f10c0589420485144402051e450989300480c2b00140008204a02928002082680040040200850606190803c5025020008a310060090a084b091000014680865082912428e28222a04863ae10320e021ec02190442020090d11801c13d1e9220a8ac1044001403802424200010841650401880421c41242036804180004060a120081c0489428340302201003646000a001305091c8312a68002425a8081488b81910029020034e0664300c41050800011040866181210f5052802148801d0b1c5a8079c08898404cc86580ac0d708300018808c80090004e074c000120004048044790000c01000e06c6542082d0244040c00444289004e204210200c05488520041100482122806400700b008b228400402004409601119cc1204c106081426b610576000030a057096088ec884308b702a4012c05a81100916906348c02c042920a3218ea430a0a8114085be08052002b8616a81040c0254560240040c2a022508241020024140025a1805cbd1880524b1c1808250405c54046b300422c2c5034f44410a0800028100202041001f2110010901b805384020878c4f2108ac41c21080106322a702281b1100a00042040014100a79282201231081f8114122442d1c88090b834042231100d8a1347051404e22a305003885181240432811a98025d5008483a162c900012bb1a208528ee22600640cd0170020004818008820ee088101214720044042091010882324d050669593030a50c200e03e4c8c09284b54301405d0240842a012052060e201082840a00042808410580b05a8220100b8a04020c02001002460082a06d1c030067911280e2620a10c0610949440c01880214346523a8239103712881040880483024b0810464002034440902801374c159000a502e538c20822110090e80b005120102140048c00026262101680001008003042085190331848001c8812b232b06c65808310cd20908930021018207545988e201b01a88c44004c234010c44c719220440c2075070080f210822624ce91e058290cd10924880301028c4512802a041a81269c1012200008f3866d548116dc240402598c017b3880c4294200808e80400124a499373e10a5913428100201001e3a2241201e3d8f09032000d10e002820020cf400810140604560304040110346000158000210500204c84928c084101b8201285a0b904000000410c3c000020040212042100048761080832604429011120a819180414112000218a420040a4013105016d0025402020900229c0080080006e3201125680004420428304080820020be135200549200020104000824140400c8c8444524426c423401304084fc621510d0a41414102810852e2684029d8550000488406421006b078005180a10002a0004c9b203b17c8122e1000580d2700c0250104240ac221004808000520429050a42107070005411408022402106428001207818000fa842090d42324c504946580820a004f8c4c183600495018ca318034900e05714292008a00010a09068310000000140089140044a130e2c100035000c0857b7213c0026620b002013045e00801611482048904b001215004010a00605008968000400928822801c804460408c14804200274a201300802010100108164c064105020141a59000603208a8300010200c810c0820caa062b83003a50040a03477800261300342608300050901000043788448404a84487c04601ac9a90e40860118c060801100a7080086421800210208918e00c4018e022050000101606484288200a7102028682005510ba09430a8a6a88809102608006202b800009020a00e504a00c023480800111c80820210014c8540148019000001cc609c000c9200094184050000220200103482650890e88c403a00008062130ea532001c01035613752240821069b402805a1c0e43ea58001132412012a90b10822402924a20118067822815aa40825125091263aa110141069406a911180aa8050020200c4310880220c1058406100880804c89050010ac00a904842009108432ac6068211831224022055a10da0c40118030640b22041920080080408863090c891a012a50048098457299a401142081420abd84b3e00071a2820a18054401600bac00223500a61064028d9b418540a66c000080300c68005813020800550060704002c002201816144414704800400091132051d04c8009804d2605ce1180c81e278204f100732340c90060360d0012180e2d215d4920c809081c120a031e040008006b430808689280208101060a010201002192098c00402088a1803aa204200500924712540551604041e2068a8900d80004004228c82180940064a12a2c010103022802882614110000ac100430308c0020400888600001da6c84008810c0a4808ca0fa43a9b621900211248800082501a0818448810800068186c05226002080840c080010850433206b602b620c625bc0b8021844010180250c1420c0204018050ba2161c010090e1180980190519209b1804080082a2017689423081002002a280222b44080282001001a1240a20502050409801806001404412c9804141002c08a0a100888d4050a26a0007779a009311030890108003000108be0a053101002502222a273a784a132c03fcb37ade1a31baba),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x1a0860a158a281e240a04810b290806340073001825009122c6709121100a57890400040024045000004f0e2c041080210507904561c08200d0810462089ae061811c0505400200c1a50020e800501000e23c0508441a062800090480240442008008800eb5c018753602f2002a4003211840644c38208502046520f62a100b00a014c0b80048840d885500e69620845010a04ca892200221e1040880018000142a5306e8000980351808008d900a3c110f005018588541485aa0011019020501300000203040043a2289ac0004b5808011020020040084a184a908f004007205c4e14d000b1d492802a1130420088141e05338200800a880a030ed21302805c22300048d2c4122b54501192060081168a0303811020980001214280481cba30b2892ac044c6822352592470100120604ea00c01915121812165f9c02141d0a8064400100110a3a3000000070a0000288c4a111244140201c2040840041121c284012c0060013a0901cf060089901dc2048e237400004c0805411010a4008450204890a89000a20a0210c5840010806e202436020a2280001000962f0805b298300a900240028a2b085104aa064582210a008626081202a81000804000ac0a0114402e508808040b002020082084ac3200456261580c694480200116074449846020b0025010a01080244849218884801125502846b69d201828012200019b81202102440018606d500054908880030444048054080a086101e41142400c18b31664406c0120a014008900c140ca4110900070051092150086040a922b25280228220618266290001508080102042b0400b01088b06a80a4084041487100b01096e630450690405e099441616031695290c0c200030208913500844e8c12270004b084d045550d4000180c041c16001d571600988a88240080e8a1c0011037121680822008080820d4811880002809a202586080400040c01288c1981000502205c0100862810040a000400c2e3007482808473430410a200004c20b21004400848207e17428f88001010504828547401088a008120101a40050086860580034806031420c06220609104002212042640030084380a1102800124da0010002c9002c02284660452042202026010000515810001248b463020080040dfc0cc81371025d5088408401d40100224734332d02148809118622201002404409081001c031e350300e080440045860452232100c0110020100d01050032208a90004e07a240a010008151000624009408112280404604020115244210300832288000010800682d00f124220c0450e000c409610002040445818f004ed8081c25b04c4000040420680845308cb0171420103001050209083148208304e020601920004090d040a8073037b111700000871021722120210444c20310040511e5b2f4418200520180e01469000000158ca41889c8c5c109a0c82184242020005007800d1c4c40082004494018ce1918653016000f1005100301b0524c00102811a0328780ca0a5d0c004a6c006012a89440801837804990810a0382e288286308118080648000101ac0001c80c4209664012226801a20206008401b300000804320444202300702040a11b0430b1b4324d92616c686106c428102070062021110260008000066c01080302022c00b2224013348211809c0001ac040000930080c408630a48a3a0e0284084c900f60c0081148aa403001b2900185d282980f0a602c40a0400192506c06004500478003406530c4c398c014110020801191c5800f0050002021210c20d82c841d189c88c1298d40000004b140380c0250020c117a6d3c450100460219110420242274204708000074446f606700a8105048100024c03020390608209460848205040060402147406988651080b02101000013906d21c080db90078c0d1101020004348018003851018221247805a0b00084000008a26080604211254402010310100a24408148012300045408004028122f0390004a88226005040580402004401804262251030d1001100838060563c601c00408481101200c022230c4480894205a66167122004015c0108108855d20476409981fd8100080206116892400040d4500004032020221025103310a201a0049a0004002d924000a044280e10806001321024220010448302230182146030096000d030b08050012c040240802a884017150a090504040008f8a1743f020808011004268219000022841061671080a0970063a18010002810040a3080401d0220500040cc188a40181000100830d2022c80a00008c409582080808022080b42476044101c28b80801208a88c8034755c00341c10180c00015855510590869000722418b91080564488206000218184a54b4603434114c83d0104b0510633b484068047094101080280ab0688840680106a102040080854000ca3320c30220a200a526a24a8103080542084500700048441298141804880140282421b011334668c1801214413c0430828081400901110600088849500055b030c001120c20240ecc00022400a0c025cb6b10a055204009088c249091200840284052006820330c9117034400200914b180d43235100260a90820802020068100808853a011440281a80010080040aa02408323080284220d1342a9045086a28a0012004a8060ca6d008783480040000a228203612023b00840010d18420282280048a84890205108012840441d0081900001762389021dc04c8803079c0082e4003001a4010a1c2441001081021c0201411244429188a0000287000000062e29440040011300a85c14201cfd34240c24544c01802b90302400407124d256220b19101aa48a6862e9c0900a14240000c820440e06028b440803024c405156a2411a5890006221d00a06425b8602808a8008020e6503c1408802106442a00a495c6800594391d023001007884a90c2908010020020440080d690001ac8a22e100106020000064050204d044002ad0941508d0c050078441e2804d800080c5600c8000bb0652a140000c000885043c22002248a99028405108234b3805508d81089000e8194028068042a378253102050820e1913010c4260012a0027a036570401d6b800880080211012009048000a302c1108501e23800405000b820052c180200350501c40c303ac8823104085802081c35004f050420084101a387900000510120010801048f5280442448731a24480520c0067001630084a68409028123c0a28d4283082da74fc92abc21827733b90610f5524fcb96),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x84000201a90524ea08a200401c0c000c41095400514d5180c001910034872200a10b3405f20000d04a24b8c6028820045842121a490842f000408080080086298828080475000a108864980400082840232c8800381128e0440081090144ba906102900590000a00184a50250000d1004050720814105005810ec186909410980202004ca41052023456208801eba40008400640d8205001088162001008820524e8381600d2084e48065040714616086082002500000142404a88407260123884e02210917958034800a04a0888220a800242180c200544846711240001522820112064a02005c48400db04e40225a3002a411d0003048466078a5211032a040901089a20120300900043080450006941377020600800020461045060592d04970c886132925001d0030802010100585b1e9194158c201a401800e20088240c9800874c3321c38c80928248408805010002b24001442140641b4204401a206120004e4a230a148b9050b2828215020c0208a2c14107845e004090382c4901084c200211ab37378004a80082998000e4231924c0001400908040c20e0988080814000214002063e8248508913000193020880000340839b62897001f042000c2700970120d90921501201a44440c000d50b84172100035040030254d80d010a062010014b40010098080406490092b611200200020c41a11000a42cc300826400c0c0200188a12006808020a02064464023266540000c014006901130190040a558a60710520382601021c14256400802a401052240804c442b40f0b390531229804240004868090091c005021042024598000015000806030d8144200b0128c2100470442080040b1330507110188108001c021006050008910ce1030180121344040a101903402041c182050200040423b884009044216801234c1a80005270803352a9040d42e8868210049a8040144e2ac10702100217404140204138e0000c9810c0852800000107244290095800a682500090058100185060c032c400a0025c09004895381123ca011002414110862a58200330400414060035408a000818830142000030e5206a221090040442af0804a0481462c00421200080c801100869000c410000c215c46401012881a00c5170843800290899b40c28089060342400060912009480c8f000c220a806c040011241d0198012c40c2900f14250038940c40222d10444a5006210300110210682801010884402c642007001682c1840291080000a11518c2a808642000b83661c082140070811120c200ea40aa800003000800554104464244a000053104a20104609010417209008a047247808aa411c4580503820200610048a400540541883200c002912010a093d10040201400081dd1400a1180ac8380d57841220004650c102a0120428cd80e865660111600409314b804880020448ac952482a1285820645209c996269280004d12a48321001040041108114618a8901d6a02074046c50840240070095a8b8084200134001050801224404262022300180020cc1502e04000104924403010606282009300050a0012840201f8291864c066216018624080002500008010621440090200084a04030302b50320029286044268000a48260078e442012c4b960805812808c20002991000802022005a79038400997100a00000002726c6e0e482e0251041258061020080032401002a524c04121c110802c24735412a4444240851004630684a80060e938812a80126cc802060282105190421000522a1044014024c829776110802b46222052e40d1130440a1800a905082341212a08222851022e4486204719804d02cc20420160ca0010523010528040004402620a0e0a028a02422c2040022e4001312018054a00008a105048240881c0b41440184402800381608481003201a0001426022520094a08856449a4020384185000100804000d24200b280d0a82c8021122026c8132500989480c811400073c933040016000081a0119c0200020d008742000424231078609c802c25d481030186f200241a8813322c1040107940240ec8a040211d1810078048010212010802020017b2484407b4d07c004001942002aa001064c70181c022e0dc44203b080200681200490c00c556870a040000039206080802208401841285136300020180d282b600c0eb621048000910080a0801e90490781424010444802128023882e1849d0488188800aa2dbc1514144e5a188408000409c92040100abc42e644202a060405220c06100135849082182138814e84424804200140ae20311aa4210220106011080d7001041021845d02028449854982880224120f880c26508803818144540a168a0859c4620c4194280500806014c4228a0030a0112200c0602300410420c0c042200e802688d880e10540a00820800082584148290e806a408286856822a0580028e102a6520000e8002c014fc0a0c2901810718a001080380a2600224a1608aa13da208008e4ce6a8000c09125820a2a98000017441271820d829301a0180d2902a60820022a804008042908a84902400180022430a2a5090000e0148102a2a29240221ca0041002281060223905d20100021aa3803c404b4148918e485d020507090061009c82800213508a06119710c0144002049f8420500df00303402089804103d18a2084800461ad20069a88000040801f0f0920aa4f80040000880843004181198082260140005024830602a0a20416020c1906050420a310636108a4147208885190d5181848108c24008d41004876814408806810c13e00020010822c20818288820000a093a400200c08c8250060853205100404026c11060a004118406080704299002207b000740265e1041920ac204840823805e800202440821030850880181320314401050080a3004808020104566550800a684202004411900205a20241834102202210560480a62022d0c0108330421065887821454608d408440a4258c00810100220a012880403000a3011422002003304081186e1027002429020c096b642011c18802707035030004454c9011000124a30004208810300a542466100c1801b48480ca11083a64c80020708c202000b800050490d28c2c09004600880c25011cc4000848109027353598440041c4222a0600048010880081f4c81a048104100e0b2830d011023224804602a5822e00285ca54c30484610a31600000800c1dd100a1020084c49086720940d89a0a818310a600128288034088501191c3b01922800113124a0c0101821f004100300016104912c440288204656904110038447a000420000081884ac30a9201011040005440063054085ed83c30ab7730c190a4be0af82daf67cf3112af2),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x21125a6a0705400c02cc04c4180020901930c00401ac00080eb088e85200a02350800015c149217441a44008493284228001192120003001011089f00004a09681500416604a956240402a401426920300018428d129209270398020083a0382949292200200c20006d082bb80040210694220404100924cd0055551202141025823470200183001040888080985404a460b22098a620008c1102c0a002b0134096c958008048cc8c0002004030000251803000111d1fc8f80c091989c588a1102118258460042400010a008a9068430c0070061010c0444840804a21884580552011080a8d40010210a605810e1c228014130ca04113000c0922852610dc0060c3000801105126124c009c002882081005a710498014200303430020206823c082052194095ce4c000c41a201001a013020a07001b246400944e22880a04084060500087c12140c81a1c0c51044430384048000522221ad465f42102400000163210b6241501ca230032104140100e80540d00538211882c4428a200411100aa44032011180432015020c6021128807a0451a23200682884000a84d4080914000a08403828123419502035041b0286f60e228000844401103505804052040850365aaa015d000000c0628303500610a04401020000bcd043801f906e00a0008023631201005234209c4060c78812911250a002440401024800206d05016141810f01a42b00984288139020441822c1601c50c60284181080b1084018a02908392922424090023650c008050260908d001c2a08022047050905030642456001d80e4070006640180316280301038000c601a2140819064889204102048e3820000dc0b15483082509106609488074020a280600c19064040800c9a0180325a08a1834164010820011324038352c224401849901020080900521165102b0dd040028582424c80a0000764d281040080ba44085221005640601d085101981448e6210000100260001240489f1484c020050928a0e78222f70240026ea332002000222220401800b28000098c8430d904012c90340240c00498800a422200c40005008532016803d2a40614207e10234a0a2820010c0115c640010a60a0e08100908018590400944097400068244490048d6010698a80200062400aa82300c6405480880688dc472168040089285441c421a49043240202c00400072816a2020e0141030820415b08295840c1504204a8b004704012ad0020d4020047822001210105521201507180cea09090044120282a18c421884888d00408c256a8000084208e8400401a8430a8730b0242804449c000841008118122281c0e270d80f180202014110400825201341d1543102025010408281109140aac3004043d20512294540070180c284a061000024a84121048011520112c80b093006a20108d0004d00ab410452211442ad040011815902804080c046821620c0810125140102065e18320800c201004001a8d021055011044c398908228a0222000140b1180009341908040243d99402110a8832e80070000070c208eb040044000161b4904c01540204902484e1294148206280100514cc388630f632880d24430480d0002000010102108028858424248dc09214c28080b002489202840290202032a4422309a4d26001944189880003185000403604970483800090c0205b30490814281a0896240626101026903040300084344090102a9890b028000600e0b514840a205908044991c00200642c01bc13221083400392810681098100420320188053c31290c00988603202ac14022f3428c2a4000812040818a150800210c1280600a6504090090330212040a441c1afa010000f2d002020512010842009f89820000ea080aa520184008041c444d1580c400152482087b460e04050822401a48c080c181040200201040c18081892c012208501038316f08209254001180d459111c1008010c0252a8082b800020c8fc802108402450202005a78000402fac1c1128102420660480481053280300a4184200085428c081024080012a18a167a20141aa0260308c80184a461e5008c0260210040c840b040a4e001608422641ec01a13002001c4c910084d0228109456838030000a06848caa04048116108006010604b2040432301234882c0a140849066d0201848000e0907490360100050c600008c8c114c0032592c8622112a6020204a010a0248920068080a1942481d8921210d08a008420404000020005809061125808a63786308e1994500400a30209414a4390920490201540190496c340001100106b882187000007000ba608a8442014cde12010084c1648000c46814000222028a20848ce191044055042058ac0010040218008260c3d3020401452404081823420b101808100a04d40c400105aa114422510416a80590005884022b006486809a4402544009042410a920000430290a180c07001514a245025e1010061aa81448440a08104052020461545c1640252080104414020200c780d872381c0a2240c40804108001c91100a12068670a8610ac010010b8821080000ab521881005888908c2118c2a0a024110048482b980c705402425504042400220f100201582005aa4010710068a90210541810d4a086d410208604140382022b40a70001001a02012610492c211c1150a4880100b42711d88b0088095013180620aa80123000200a8cb040358900491120b000174811480104d0c0084804083828328400131d4401840020a282962043f02143012a5e00b4026508050001180222128008c9001812016049a40104d861098c80000a6800c010222220002002662bb20012077a220f3828a4850020190947c890124000320040000423389140cc045085c03013500422508112e80801040a59370000280992120d0a00105d86a04534425004808020404c90c011221a560e0126440020840134160c2882d2600c02c98008101304c180300a282017008948330448520860954681d800020e38902041024889304c081422c0318000e040600a34600c0133000701380dc00351213060504850710220082a1c0058848320500801853620048121224a4e084a028c01084680840c10a031851c0341a20c110204e408a10c806a12c07840c14340505b020009204010112002852444a408f183011c8216250040246362008002803b04fc00e1059e8000204011028430056060a3018000005d402aad36050810250100d056044011108000a23837b0a06c105602054c16240a0e010828001448081590a800108a0b002622c5102f008a44203182054026100c440260112a80444100228a111a08c420e500581500b80401410426006229c0541236842634000001204217d315ac2222500009010e06111045181c2c09814241f08005030108102808a239148013126c007028206402c004022c118001939d4814c2502081e20b020200616060021400c90472d00408208a001c8019243245044008006183001d843250a248180064410298641400a21c3840d0328420400158a80844025500d108c2290081091101840430070018610b04a88028400012100310d20c42044288d1c8cc48180f89fc5c44000600c52000060100200018998900800d49b4816406a00281a044188002328c8226831290150c80808881040060c002071620d2041420245555005992480410102214b04201000eea085b0002180200224a494a0e02e080200ce0724824a458a10c0006024b214012a01012354a90334100540b482900007c8844040060002424c4000a210a649080112c117424941d4000085620280250b8886b808001ac01001864c0482000c119019a0180150702b2d2442000000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-30049) 8400 1598 38352 256 classes (25,44) 803 800 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31201Form24

namespace FusedCofactor31201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1469350794) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31201^2) : False := by
  apply PowerfulCofactorCharts.exclude 31201 1469350794 177 [(-30751,5280),(-30049,8400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31201Form15.verified
  · exact FusedCofactor31201Form24.verified
end FusedCofactor31201

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table30977 : choices 3872 32 [30977,31033,31081,31121,31153,31177,31193,31201] #[0,5,3,29,11,3,5,0,3,61,13,3,7,0,3,11,5,3,0,7,3,5,0,3,71,0,3,0,0,3,19,5] := by unfold choices; decide +kernel
theorem exclude30977to31233 {b k x y : ℕ} (lo : 30977≤k) (hi : k<31233) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table30977 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor30977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (30977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1476425704^3*30977^2).trans z)) limit
  · apply FusedCofactor31033.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31033^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1474648999^3*31033^2).trans z)) limit
  · apply FusedCofactor31081.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31081^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1473130357^3*31081^2).trans z)) limit
  · apply FusedCofactor31121.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31121^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1471867804^3*31121^2).trans z)) limit
  · apply FusedCofactor31153.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31153^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1470859708^3*31153^2).trans z)) limit
  · apply FusedCofactor31177.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31177^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1470104767^3*31177^2).trans z)) limit
  · apply FusedCofactor31193.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31193^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1469602012^3*31193^2).trans z)) limit
  · apply FusedCofactor31201.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31201^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1469350795^3*31201^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor31249Form55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1467845745 (-25199) 18480 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1467845745 1598 38352 (-25199) 18480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-25199) 18480 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-25199) 18480 1598 38352 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31249Form55

namespace FusedCofactor31249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1467845745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31249^2) : False := by
  apply PowerfulCofactorCharts.exclude 31249 1467845745 177 [(-25199,18480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31249Form55.verified
end FusedCofactor31249

namespace FusedCofactor31321Form64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1465595382 (-23129) 21120 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1465595382 1596 38304 (-23129) 21120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23129) 21120 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23129) 21120 1596 38304 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31321Form64

namespace FusedCofactor31321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1465595382) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31321^2) : False := by
  apply PowerfulCofactorCharts.exclude 31321 1465595382 177 [(-23129,21120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31321Form64.verified
end FusedCofactor31321

namespace FusedCofactor31337Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1465096472 (-30615) 6688 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 1465096472 1596 38304 (-30615) 6688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30615) 6688 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30615) 6688 1596 38304 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31337Form19

namespace FusedCofactor31337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1465096472) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31337^2) : False := by
  apply PowerfulCofactorCharts.exclude 31337 1465096472 178 [(-30615,6688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31337Form19.verified
end FusedCofactor31337

namespace FusedCofactor31393Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1463353625 (-31265) 2832 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1463353625 1594 38256 (-31265) 2832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31265) 2832 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31265) 2832 1594 38256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31393Form8

namespace FusedCofactor31393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1463353625) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31393^2) : False := by
  apply PowerfulCofactorCharts.exclude 31393 1463353625 178 [(-31265,2832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31393Form8.verified
end FusedCofactor31393

namespace FusedCofactor31417Form21
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1462608275 (-30535) 7392 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1462608275 1594 38256 (-30535) 7392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30535) 7392 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,6,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x4808481004394808b0d4c900609000142680c10280062210a128060001c0144c048a0425032320389c00241010050cb00d20800c8380a1099448010208116000885a1001e284c8221054042180403931d000880c1010006bd892282380a1100844c0300300d3a8001002315054424009080104c03a28840c30210340410d90a1199284000052009464002814c00ac060301084123104880041120a2e74040400140005010046018d34a75421088930090060034016281024001849840921a0018808ac01068200801208c40c08d00348420223002220710202052135840089e8229410380130430c48051581c0402460498405a0080840cf034d03a89e0004042000120000a12282c91022a52860b80010166805000a8a623204605d0800838adc0068080060b059a30084804001048d04426c6880010044820760a4941220882274600581441481182281003241440044249004254208414043e000002e830223a010221c121108808019431402154166e10044010a40407908210058410a9e000450c81120000a51b01900a0c1041431940b44042020562a92031045008630ac020410012051341084b9022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30535) 7392 1594 38256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31417Form21

namespace FusedCofactor31417Form96
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1462608275 (-12985) 28608 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1462608275 1594 38256 (-12985) 28608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12985) 28608 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x929d2000022668288408080425520620301a2132c10081a21823034011428c247808340808a210710442020250360280b14a0081212825020058044a99c004409804ae01a0060c080204340d4281102000f1000520cc08415200360286001810086e2280020288243cb002c01080c944008831452c208000c087833130a6a0880a021022000b4017a2a084800801c30089dc0605518200914c880a04204c8880c1b144080c04204c504005038c8100c210842834282800ae003400c68618c5000c06882212312c125044080d1611428001c4354012c882c8024003328004c0c85458040008283241080090a06000f140000a41a000e14c00416802611200800383d4269885010120530440111c0031601059488080820482500800458002d449091144020000d8820015a5844612060043020c82c8031040a6410049001a80859014080800844008d3602990149902069228300901580108424603115420d4802820855090423c04c00a08c53a01000022602500426d002c5881ae4000002800452003c8286058844830e0022042040826221806044888020b000a5900008a4b1d0c4104082044161e200205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12985) 28608 1594 38256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31417Form96

namespace FusedCofactor31417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1462608275) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31417^2) : False := by
  apply PowerfulCofactorCharts.exclude 31417 1462608275 178 [(-30535,7392),(-12985,28608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31417Form21.verified
  · exact FusedCofactor31417Form96.verified
end FusedCofactor31417

namespace FusedCofactor31481Form109
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1460625308 (-7719) 30520 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 1460625308 1594 38256 (-7719) 30520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7719) 30520 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7719) 30520 1594 38256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31481Form109

namespace FusedCofactor31481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1460625308) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31481^2) : False := by
  apply PowerfulCofactorCharts.exclude 31481 1460625308 178 [(-7719,30520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31481Form109.verified
end FusedCofactor31481

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table31233 : choices 3904 32 [31249,31321,31337,31393,31417,31481] #[3,7,0,3,5,11,3,67,7,3,173,0,3,0,5,3,11,13,3,5,0,3,7,0,3,43,23,3,83,5,3,0] := by unfold choices; decide +kernel
theorem exclude31233to31489 {b k x y : ℕ} (lo : 31233≤k) (hi : k<31489) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table31233 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor31249.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31249^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1467845746^3*31249^2).trans z)) limit
  · apply FusedCofactor31321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1465595383^3*31321^2).trans z)) limit
  · apply FusedCofactor31337.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31337^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1465096473^3*31337^2).trans z)) limit
  · apply FusedCofactor31393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1463353626^3*31393^2).trans z)) limit
  · apply FusedCofactor31417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1462608276^3*31417^2).trans z)) limit
  · apply FusedCofactor31481.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31481^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1460625309^3*31481^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor31489Form60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1460377910 (-24289) 20040 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1460377910 1594 38256 (-24289) 20040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-24289) 20040 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,6,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-24289) 20040 1594 38256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31489Form60

namespace FusedCofactor31489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1460377910) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31489^2) : False := by
  apply PowerfulCofactorCharts.exclude 31489 1460377910 178 [(-24289,20040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31489Form60.verified
end FusedCofactor31489

namespace FusedCofactor31513Form123
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1459636342 (-1255) 31488 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1459636342 1592 38208 (-1255) 31488 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1255) 31488 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,6,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1255) 31488 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31513Form123

namespace FusedCofactor31513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1459636342) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31513^2) : False := by
  apply PowerfulCofactorCharts.exclude 31513 1459636342 178 [(-1255,31488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31513Form123.verified
end FusedCofactor31513

namespace FusedCofactor31529Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1459142487 (-28329) 13840 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 1459142487 1592 38208 (-28329) 13840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28329) 13840 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28329) 13840 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31529Form40

namespace FusedCofactor31529Form77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1459142487 (-19671) 24640 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 1459142487 1592 38208 (-19671) 24640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19671) 24640 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1212a94a8808003c7124211982010118a810510830a6958094080900b6b31060380700392a46049801d0894042d80104c43140c34c015780010c12003620a8aa12181410506254201152002013d44125014041382412383c434800948804324c1228000668500e8590348046e88201292f126020a2102eb410150788400400c8410960a1136040568301851493644388a0213006086713200b0007c00a831612f0242a920300c940a208c64bd00004030411100030091ee5448d2a419204200b85061095cc10c412105901364800eb0000c11c08b8f164005420c714060508a80002640cb02b08190a88e000006930c280204118a200052051cc4801242ad41a8182148406249181d20733541220860020012e610004c200d18627021100902242400b8602812902444a048714888d140802c2b6180000d711380201410202480088da0e09c128102202d16470824395008521882000724908072a88e22700864d002088d60a850012b60c90141503122002c8a3984002591701a01a0862800419a09802c4485260082800740e264210060104901f0a014414223070488ec110444c100c1c02508891015096000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19671) 24640 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31529Form77

namespace FusedCofactor31529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1459142487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31529^2) : False := by
  apply PowerfulCofactorCharts.exclude 31529 1459142487 178 [(-28329,13840),(-19671,24640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31529Form40.verified
  · exact FusedCofactor31529Form77.verified
end FusedCofactor31529

namespace FusedCofactor31601Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1456925295 (-30351) 8800 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 1456925295 1592 38208 (-30351) 8800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30351) 8800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,6,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30351) 8800 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31601Form25

namespace FusedCofactor31601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1456925295) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31601^2) : False := by
  apply PowerfulCofactorCharts.exclude 31601 1456925295 178 [(-30351,8800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31601Form25.verified
end FusedCofactor31601

namespace FusedCofactor31609Form45
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1456679461 (-27559) 15480 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1456679461 1592 38208 (-27559) 15480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27559) 15480 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x44400658240002040820625a4a2cc006406094000602401000508c12808c0058042402006100e60062b099c00008a420461060020c1642608f20482400015a86000210e00cd8019444a0c2f0203045460a0404228811001a0048c1ac589e010393014948104d0202420200040732001242004400928502881800180848010804a46dc14c820010880d15000481d8040000228042040401222022c05880020540044410c6922006a38a00ba4062640111c80087008404e001024a080010411a0200886090410202080c22844009040008682a401240021530b58010082b19043382016105c4c38800c1304e441465001ea490a202f6028080a093340ce040102030004041401004c28088804a03764214298007426401d1540d96160220f401001028813dc28e05190000000a10c8a93118b950000380c210592a94804ae401320c01071700401a44240a0200c0004c814900085002a0f0d42889000008142a0e00181a00051800021c141630402cea20419000882102809084044098690cc54c005a001050022301054302b41a0942d288488608b20153a0b00d1082851850000012181096cca240a09880222b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27559) 15480 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31609Form45

namespace FusedCofactor31609Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1456679461 (-11609) 29400 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 1456679461 1592 38208 (-11609) 29400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11609) 29400 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11609) 29400 1592 38208 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31609Form100

namespace FusedCofactor31609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1456679461) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31609^2) : False := by
  apply PowerfulCofactorCharts.exclude 31609 1456679461 178 [(-27559,15480),(-11609,29400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31609Form45.verified
  · exact FusedCofactor31609Form100.verified
end FusedCofactor31609

namespace FusedCofactor31649Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1455451840 (-29601) 11200 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 1455451840 1590 38160 (-29601) 11200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29601) 11200 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,6,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xb665120504c401230a000002430210a9d0580688414285a510910c116418082a1815a0d049800b40020a00444202204c348662a320011042050120a0b18201675102034000a30000438000040a1507000ca00541e1a85112060002640a480040080348848140407200990600838b818420b2552900954988c5ca80001c23200000014219100814409ee147021b2c2c0441e8020c003a13200e8aa11009406ec842852020a0080261404819c0802040600017b01404050499828ca003d492144261c400609827223208670402c20b90a985ac00804158010d054802480004061142200482040110c120820404125040008208d00010e010809c00205d2031320088e4218d24400d471402c400102a0022204080802444045840ec0200001140240021101a2a0008084025236e0a6420510300030109000921002200494204840400080e641c980a4a408268100918358b13c0200202114408800d0185e040608a8c14870066c00ca2250480002b50c00041060b2130479024001148408c20c0080730031584ce01800b008480400c20080028460940400c80c128000c0420410312d25166088800cb048000422b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x142140283409120410653882000d110b402a890d4000404c8b0161000096804103c820ca2111588a008291381990000448904224e1058d8405200000813463c3005110551042051044580088012d2010080cd0984928120206095906003298385820320140900046840080674ba021430a009344140041300f0041405844460501102223c02808a11213102204841260440f0060e52080040070c40002724e0040d4002c110c343894c03701c0040005030011a03410064916020c70b000021422298029821950024012201514002141106a98c86148080018404e80228139420300225c201049089110c801a96097a08001000062664a00402a0650001d408321a805a442880e401a80008bd214300c301084c0430109480860741844001890003b80858181018140014828416c20354a20143201202d2c3095004100422004621421328608042a02840021023c510b8867a1a00008104022ce01415028150451225400d2c4148003285681001630c04004a0061a224c10e10018003689c0730a001a0806396c100800a000049982121c49981900040b2030311010891102a4e2031174070316300042802238032a8680202a21405100922541240e010110956240032240201258582074101012008c025284c1411890180404c9480e2048c8300a01a218a2186a800200300518a002432088cb40130002891968304064441451009804680419000026884256132d0005000518242805455600640083120c0130301025883158005a359c281ba27ebc652),
      (71,37,5,3,0x1164729716b1d977f,0xc1210080402866824085003240b0a20420a0803520130a800301022c03302000d06102034200c8d00012094468062200511068001e82880201a8384841600040478800f0580068c000200806c09145480051004820070c85a147c0049904194180894c0801e24040000a8a200e2900078c416366006e048200c008b012050b1608884100100002a9008b015404b340e40290141131140405a280020848808ca80208112038108a0304200001b81282018ecc210088b14300416a4811815f08800b0411048421a2c3807008a424910580040000176030000a1035064424440440ea0285c04cb042002c05004100345351614002814542032c04008c0b294004188402124201900c50114823410e2723508a000202280008ccc410822084a1550949ec00201059800d4928084c9004604e104200b83c3021020196424402028321104e04001c140044442a0048060230106e68439881800041226a0108620020000a16f0602808206e0949642d0d80681000840ca6040c4a80010c5802414306001016281195598481182c4001411006902b0401a8401642602136610b488424300100c1041010011ca8a418000106008c241b4028d800a080846090940d542c00648c700023008b810087c6680010c043990a2920119100c00800452881982d86a20015a2504024211891c89120002866808e0088408a004b026209800004850a06509150ca11005a46089008004290c9004808960818129018f8828b002068d902122540415274034011c801c32082c282c0c408020024202c00c4a17214328108860ba6c011113004504028252386160640182314160082871904019164443200c498a02101422b056a90290000000000000000000),
      (73,35,5,3,0x1eb22c742790b8d135f,0x2c002b700040064a10011c00000b19674080209a36010082008c20a280e0de0a8800200012841000428580422081201251016528024022a1081c300000421c0321300015021455001008002a01b0842905886118a4004802020421018000a00302a8500c8a49822041064840025088c010260200410a81110040180254a94001008380070421082c014300c94888800044c00408c140412421820280300802219108a0713023252004e084080225004250130408020488831a021004b0000122805222200891002820029128005d10208c80910e18700901000608201780500548101860401210140800c023250020a06412104c08a8804248c822248800500204260404190820640048021081700228054218040004501e20c0406421400014184c381030801304012000910e0086081214a04600060200043104942402b490a081c02032000b818c0e800260201c0828496a012149046100020300031029424083080384480024010640086040e190c14000142130101823c051000100c21500a200740842009001302084c10103210200500089222098921008a8819042413028200526201800814042401030c0409500500f4020830004048070c3844809882045d000a44a0020a00448802222500a24000069004202c608890200810640521005220081083900252620647028844c220080600a020c2124101418810019100008889498061401a0842107000e08040014a95200c01004440a8410020320401888520010930410220c92898050aa060028000c0421020200900128c4308d04a1086c02a0008040055142054000642601c210000061c0842a201200a534045240240822100d0a1000410a400020008a83d8380a2821880208040362c820081734c6800001c400429300100076a001a0000000000000000000),
      (79,28,5,3,0x130b409e755186fd2f37,0x43408490c921010b822092059000c032e10252405102002005479958080043862a11c1020882580236d00022236440a81008990ba0a488a00420000260812006b808008e220090074034244609a151b00226c205093000122a068f1c59002220048403861890040a260a044a00606341004d460044104100269080e84047a60222a414204001242a0216089421401219016019020208490a0035b2008d909030ac0121022a00c501c52082840414508602300160a61402230c20cc440216425501583149001c3e20a040840060c07027421e016241080832000c21d420100561008568289c0a14051809008018e808a8000a91042849522108000c1ee30a4002508228d02400605418150404c61803320402108a11016488003041e0e08000e0c1108e0110a081062552ac7600a000204180028ca2c21041206ca08082095000068026150238c10207224450280984048000196a8243a420020950990c80600e4012028a9446108004028aa802020203942846142938081e08600580280090d0281088a403949824911100010401a220d0003b5c015805540e006c001a80414841e20b50810240020c1590240174028314041928035303124420202800588e01d11024088b202840120421061845185084e041708044211000b004d01524a018260120aa74c080484660082088c248400408621e0439038e2e0380620800005209c968404020000c208e47004a040cc851a004988041e50c04083c2e000090920018501601c0202704802791c4120058092003810801be106a4020000324086088660830004c0000d48072012100c05e020d30810118981c10802611110446501d14a00060104120200842124b4c0804c2504e2c72042101200253061888208625126004024b1188800202b0c202670089b220620048588102240035a40c101424a5240212080a040a124802a20803411446404004421132849000849a41112a494100d24002349150ad450080b01408084c41123036232040020001058808b828542402480e008c0225c3b00460000a2e60410130040e2083740040348028914220130b409e755186fd2f36),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x240c0306361192a000020134003010ee01c42600220ae04482424080090b80000d8014408c0158c2c80a015114808022313c4081001180b17612400000b9347122890100502a2020004648b2011014c4000e89080042a864c0a24c014030000804494002330d98120430860104828408115ac304a00903433b0080000c04140421c0904c14a48222040408151060e974002708402591051005085040026400828221961504484882a216240a0000272085800824825001a864a061009800370088240e0a2c8323a0c028401056180410b8c204b80100a028a00200740780e1028121200c034604000110ca4011c64010040848840292aa91a83b21c0200468100c0a0212415282400e30981200071102b402012045010c20091a100c1592001041c04008428031446203010972b4225008b04806800044000010482441b180384b8808801c04136612850280180008c00295006145ca26185958218020000902508ca4308c88982089000274080908486020c80490430a02a02010025893c020000611016c1170002d1102d4000d70083150880061100220a200e2084481e400054c9088401c8544210819a088c32c5080006400064000b40a674061400603408800704021b42203828959c00a80070c00818209064090aa80480490641a400c924a0488a00510251200451844c05401098090487b08404440040c90250007022045c8092a408086420422201a70e008080130608602182402dc9003012710c022100421724221c121603088220001a91100062a308a900a40606700a522212c400010c4c01582489220138210209410e450288020840e80606140010400804438a9681621041f1084a9208010a418a32020508403409800c020106953442801a480503104b0b2802c28080001406020600805601d2c5200105224444292080884038840212444b8400041d921818a8041440612d2300000184340a3a802090183010009040c48c9017211400852c0980801112081c971f9814400050102082104221831820a044048638004800613a9213908084423270092410828418200640092990280a734000280027200400a83c89702200010e88430900054c4024854a804040316500ca0015c01000b480202b1410a870008a3100500093d05045940500140089c20b06020a10f02020022c29103426873a80b1372fea31e9a),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x16015811610200c024b202845002844520862c70042210021587c540384c1180200240e42280b90040c06430097704220020801203a4c0502a0092844d0a55406440000ea8411112888c2100248090408152c010b180291506005201160a3ac801a9100404545c20403a3082801089020d0084071081aa80128c423198888104b180c04144000c200c29402159091500540353912048040424861103031420002842b8c208580706284a0100264c19c800a40288128212c5a40007410a028244100a260c5801109514ee200050516422440022206846406740100842021d11090038a0800b0005834266100b662201004822568481050a4035230110808178c0381e0507810181088480410905c6106421010c4114006009ca1802094899044088960000002c00380b0fc2b3008014c4358604b008490028022b400094d02257404060223e06c03002008a1100e8143904080008b9cc606000a0d2910a4b92000402209042700511c218161100a20c0a3181000411a8900c13604000a0b6600aaa00a20002f013809a40400c0803189859860242000d084497860208e1d1703080800044206424284010588180581f10810488510240d06000705ec8080081080552091202558007c6290400009f01388120a0a0014a43b9c00210460190800482013470d8b2108204088102084268d87164020900084c031042001cee12940028282408e407c8000104a31f000d520244825500840800809bd07000305812045089040847c0d00c08d04010a12130211000080860745c3882030f491085800212030cd0c8c60081801012c80e407a00022802aa80336828001036418048ac4100040c62818228044340c21c4500721048220100024e92844a58280030319ce880008104e140b80442880200601b03e220301017522059480016a200a004908069030d61194008066a1f8680e001a000000348881104c8948200c29c803001441184042130431d0484100908840c040f0503c0e018f4080844062560128504090b52209004022336804332160d0006800828e0048445c20210804017301310b022200112213450500023b945484400d183228041120a02841700012d1a420a408a0128009cc19320040290a30700d08218ea10a00021460604430921010090244e560150054484d42014a1802180011410180c69040888cc62118a400aac0847010805820488400a0862e01021d151010044ac009ae283440250030544a00c68401a5408104809200421888a444410ab80001130155285910a4802a050192e0240082002210774806130181004e80a21381200200c4190e0151f0d420042210071a30825110a00510a0269201802043440d40340000000000000000000000),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x2f600c230a3a3042704c224203954d020a94092942130953212c65915ad10032260188038021d264cc164083803198c68034e0941948600800a6080c01004396070e5040e4711442e50d40d1491002002102805448002102f4410784b4b4284f24aa53148a24684884121303580001641500324e0070443805602044c31018d8343484a3858048002e095ac5808d48172e5202504020e06409b100498026401446009442641048c808224028a95602d8800201d40002a0082388628917640c2ac20c0624820068b8dc10c00014021931244940c6109381068db03b508240008010c121c02039082a00004f84084c42a00149847002261840010345101150ada00388068c34096242a058b0001a2292294220526030405008a41020288935009ac67b1c4980328f6423508782394080490021a6c084000920b50007021c2a80d542d081464704a8870e0800c40c2528201064061208885c012878801144404401240001121110eccd0001145168a0390648826082908747a1918a8a18012952322d0310386e10080a500ce2464a5218d828ad01843801000005981152026ac18f80305c220460479200d061c2e104841a6428b6851890980c10100008a0a1a6b001d16c409201ac00020012a08500c4900081d1884840402438300939080222000415d824a003c00183c008004205621d820485428809818500d08c8022642331914a80c6c4895024089c51208a035812220518b423cb8040014d8e70060820104102020008d30b0112c109104c840421059d6a46142a807049888298910420e2290a0bb290b8e84a6e8284a238210448ca088c90700aa14312b5cd042101099044841a44068658800202041040208300738d9400100e9e2168c5022240d602882451c8812054891b180a944c66213220098858050c0c808a1509020dc235021000801e0c001e002920dd410002220084e48060e1201010908c5c0800491805082a40020001ac024811b45c006b2c28288000404180c848c50b68a132c109043a1c3058024f10310221d0600f8c1ab2025440cd00000400e10c05a8a0d8c2529312398052808043b0e04605a26254a400c28a8c4c2f17084a0832089304e028b45144000599b8444244000124011011144008f0a401d088824301304020a521811800838708a9071314085a15580aa1c207000568248001081b2c2004900814e20f085621378a600c91c6f31ac8056488a02041288050106032502214a24a22c00068d02a123481618b008e002da854404516040010c32200710c94002a1190810f900002a084e0201c2418400800120856e06d8b040e48431814912464c20140001841d8e8b002092301821aa18137448a308e20802a00015c020008da0354a8a012208098904132114803114013200c90046c8130382010520253a74095880d1ad483a000900d0e29096160d8c0461910203500e110700392600541340000d60642410890b122894652a92790a169690f04117a04200091500a0420020044945815853a11447138105387034e10040180832800803094c14839600b18cc600e08134199325c200e008c032260045ad44d31a42654864214a4814a8205954e02122190721062e286218037a0000000000000000000000000),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0x14900380008d8ca39142092600420c0046414210e306480010e0608030005c3042350808040480134050160071128122890dc02014bf141c282092720020180060082c406ec29082558218408612411c800044b05801041050200b40089518001548280112009f6402501c4204544281c80c210401508008a0029540ac009521014842d010108100120a17cc0001024410001d29890000a17000e1c732c8001a1001152090928003c702908a0411a10c41524a114a024ac04000490000431d0a0300030878944260232025c2d1900887000c1058102462450040002101f1c1800000978e10a30590640800213004f9128888100c08120108d8413784c2a10e404432a612205a80101272834300462808013448107221082861a0101847993804104c20a0ba10094600102a809ca18847104a10be22210a0099180401020280114602882601406482c0c12004c05245002002486424090409a854912040052150002223020c60008145400144544191080612c031d30828882600c2909a0a094f102a04800406099040020204800081092d0d605b6a890350b000c513010018228a809003001bc002b00a0064008918080020642a518111102025000212800c096665434d8841000078926041251104457a8024062a111003010438f001040808206802c3008a2411001a04036478180c0202c220105001018281800810900100508381294e10246059802000498882008648c3a44264022403124a0001e21900c04069060090ca0a0100606082804230188f0418aca30052415000402809a004403817404a434457040600108a881609428c464024c009110900101803129158a0860ec2088b1109880000840080322e480b2208812400801240882268093a26008010840008c844688821b830828d4484600c04004844480192013119a1483408a8840030107511612101740e011002c80a010005416500629a8c10788c062100a08103004028298480304b0101805c23c0002924601220132112e10930802088c9000200cd031204394a40e085004004840800c0a0c04005040221a020180c0f1360102c004412288061a00b0208081040078e10406004442a305200af511044524103248f00004108d9615333481800a420004202044440c52a130200080c488013002806a001ec00600480aca20c004064518006856048ab4d03585a484080009020200105c8301000902a047948282c84a18032088a0865c601a43008448115114001514080031820622200054250010244950ac8104812130920020051250190024181a09301403208a0314400a02044100c4c802842223e8429047108c29c80aa04003148042e82821904100e4cf10c0402c30a08422704091640080a31006160a7240400ad022432a611013842a190f6410d8840240818040888a44f90064200081304d062843874800000c1c7c042000100512712040d041800708804c5a1d202620321148f08600060285c60000049000101a92029442925491842c4102884a071e000a484825440042c0009a671c3800740800048ca5c00041120400019f428240040840405a109404254801a8154a0028800854010421c09c0a11510211c0520137c8004400a0954000c5488016802050410400d069100009c412430890c20d52084a1bb011a0803000c02002724820a1c147e940201d848a240a447003405016400801008085621061d00060083038400093063842141310018210432482144e298d88000e004941391b7f0d30552a832c3fb6272),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x116081134c800142045411216418916004809890590d2408a08044004150c35003408202062944148e1813c8208106022416041068025454a816040101300095012980020120113005a0731880801b00000d1094aca009884043c01904a5403420905da400c00c00b1055050638050547004a00201c400084119291104460899403404251a068020010010d541503844148a2000e8281a4200121100720c0800464441646480494a22967000020a02059010843b86aa1410011100580603a2a0124208149a8b24c11102805102c005a3300236c020806089314100008c509881b9100192214054204121d09a0c01c2090260822140081d09008080a403021a1c904404228184600400b0522b0d840051000900411816c889c408884005c03250044602c11054a811425423010a318424404008200d46c801fc4310048c122808101010808158e085a08600008309c348481001442c640c00223c50044060449b4950080200806a2e406021409000808140025243ef29ce4440b1003a202230101820818413800805280a021610642148480c00330414cc0c5063850014000af090212808a00d88022b031440f05202086859c508004002584c9ac03b002c000802001800040f0930241c84009cd4301011010390e822000131033442812012481530a416402520089500885e8400428000140142b8542084003d10241a200e820c0084cc89449405180064010012a62880032840cc20362903ca0081001803400140a81754908250808009b29202020e908003021214810054204535010c00a940490220002395080850c99222010909c315a4230000a21000d84006484061918040d00012046050168980281a901841106007852c1a008347840820375503005810080150a4580c00270060060134a2001204a0040011160568060b946800024042445828272706000869840384001020203b81884501c0c00823b0a8061400d18804226300016001030414f32433b0801010c61000200188d0800413e70148804011208c30802aa6a8267c0000084770481905430840123505612129000c501a00205640122c8248525024710860420060162100305ca00804a081304c802140046003800e130a82538166838402858800a07a508900110880019081580221068a8801b0910202200447da06100060326c2060818c4411049400c001928600f2118b0a85d803104000c00448ae1c1808408329214080001000639401050614452000545a028e00600007810388200186138a82008100075a8698d028410808400384224221060601f9030000101008380854382dc480624043140340280485c840010320a218e08010618c201112520cc90030881410413430b080c208580004040995440980222b00cc802209738402281520050098340820240102a20075129000430096d80085088048078002f214e42105a48411090411082330b422021001060c4e461060a040940346a02208506e83200507004800511228002020264204a949820508bc888259020020990204460016c1006069024608200c4400494806145044384020482048874404041822800536586008e20440128001132248810192591020304960581002909074801c0c1180820a08607431100c020c031a840048c41302045048aa92021868581114438a40d00000a08640c6011844908008a42242800a826009601490b40089000db2020a0908062120882263101138189400a04400be449822940b201012408220b1460e5852900082000288512954018a0408400251511825304c860240600168b310000110a44101b4000d2882206150069c7f16eea4269bda889701c68),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x888418201040491608800663165a20810708e500152860084c0416000080a80220200072113a08600028804004904012605e2000100c240b7809220221bc104325994278c815332c02888021009182b482c4f42f440404010846480291426109100109b85042d0268c80014411344a004404402486200252898082200404108a280408000828100a002316010228193000062205a00003059280a220200001c02a2108010204002b4000300c0820023811044828240100a10304d83490100e4401c04240621d4c10c0031262280020004004185481029c56020024069b3f140481821a0584680c5692002c4700581108100c1520002c0a001464084100048388088e80152200f40f46e00c72d8e023001a2700c0269042000e23b11208c210b410f860188402508024a000c60902202c4000a110030d0c0814a9179802b18800c9d0813141202000031004010029b43111900a198440d414400700201060110c007202300102906098da190320d288a8181148012402402609c00000020040318d940e043088220211220080a00108111497009401f08600685070515032c70c450920427021106a012480228400ce80c27400000a080041300420008006c03000709200853046040000400047402804cb00204a00e808022941a0c1000001048000038828200009800523a0341d998821c307340040c12602120365080000c20802a4010002941090410182509004300514080404042140004d41c8000100440422a00a0042802018200c5092064210092086104099a10342158146b48482b0020072100084018c0408084237522003b042201db04110b02f0888c2a1131a894102018024a2100c02040400c8401c010085c201500434001000048d0114180c80220a280b52c0052400018400000a84222e3a83109080001c6327649340041c2212500e5148d848015180000000321c140450e20100a00348901200050290800482a01813123ac24141a144c004860452a44000307210323c0134704e0a80140428300c024008003a00d10006100130141202c0115041408059c1c8a10a480902812d25210410084a03c891401e0aa212188c61001b655020009be30a160962014000002469840080c0130c00a10406081440912180022840220224094a4004b01abc560427c80200080186089102a0008282421120108020160ca08540794417a1c08844001927e801e009a095858a1000a8e562e84022e85400c182220a82014404825434411546e54901460020080431b0234000108840306205001c44080d113481326ac247110b600047a12079800450867a84811010028a250d580ac182410e000824002713abd2ce08b0003444d0c1e9000419c10303940a0822640e0524101420000140900a281a048401200002001142c08829232f4080b00030c134007b410089861130d45091990102103360438102109800560400208408c0024040c027a2168882b1322454402c001280004010268cc4000172a9004427ba87192c00450480805100140000800084d188040c870c84201720e5538810130550201910140402820e4008908046004082224109086030428468040020000100080424004880d8484611242228400a249550409220d93015c00004c1a11c309001213000202042480860408098046042800085483808a0901268902506211a9a4100c4282294834100001400048881011d64a13549034400611464200040530408d982ce2940554d014e161c111200c1405d0c099050509c0c2520eb004264c42055080e30c2807516402b8e01c08010801021826118433461a804e8298441000081aa2040e48200002502420c0099001a0911010802944000008ac64200c2a00000059001808101b4000a45620080048800106568601d0010a0488626510512344408561a815a1141000095c26340b0a00400580900e24248200021109800d204b22a021c1a19006d587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x40a8c063844880448879080b888084400c40001c23c0248510881001e4884608e002408a48c8c09e0080438881041e063a04c31192014402404868023dab40898088d048100a001464c4010812ec00440104e046fe08000034802009bc0a183028153100420042100108b8044100c91b48840b10280844d68410210010cb900a0c0c00408721800010430432203289c10004b00000200b800264d400da9423261000519908408440018002500221c49006008102882020004846c044085a6084481001acc2c10d56280148e02114201932106802054c9984203464e00020504104200081b8498009a1d80080208102100401046058010089c491084000327008410280105a9183000620708010a9da0c84024880486495a2c9e68004a100404600022ea4c0234b44886620413012003680008100941c08202289084018a008258c101910310000880c1c42944d60bc0244840904021160013b9c5014048548006c841180100f563238013194442006216306f62000004212440466445491a043a81010312702224de02020001c101244a1004ec0209201080487488c0482c200090608c0d385074802122605080000e040610440011128744094024c000b008028042084019353c0005e20980e00e24e508d4200081a4050412ca4094a60a032920448241040a1cc054a40082202409101338042101502909801d844001a2e0c9000309901b1221022604940100a140c2040122ab14a0000220081c00004d8040440000804002a00311a09043320e900010300101000888704aa01b82c508826006402409981884505d331c00081400004c80080c102945306a0cc0050684103800da208324b21110906284721828100887c021184080038610092120048042a189038058d4c081000312010af180c85802668d069c2c78800500008001136b100020402101210900d28480c4a6e800180814808000040442a7001250200600880140032403210206607c0006010840240823112084052433001300023048000009062000640066125010824462081201084030001f0330204260126001400880300205240072a1101000008094080c000bb2918090a58048424042010200046b644000800050008f1a1cb058b3200d0980c7a8402460004081958d00e048c2a100900242480430e000810c4201f088040a0c2710a3048444269260822d800e0410b05001982b06514a041808009900001408001c665d05108c0cc812013003208851a0ec02a907088800404006040004b826610482c46002a001008000110100d900001c0802200002946aa2401021814280401490322042246c04c860004983a2c00110dc00c84a054042100e640448120220801295019c2810412091024a602832948129a4105012c0800215885392380380c823d0001e564c01082100a0080680019201481170a4440011043010380000850322420097050e5818830480021a090188970900840248201b900429124041c00020203d92220724604040ae102c49511331011242100000237b0634230021114c6400e2635780400c4109b0009509014051cee4003442010481091201e835914a11c1808800046044c0418d208028c010848a202081c1480408000b6002406410233089169620192ba2000310100429000b3c9a2d4930900892010982dca84008702300060c4ad0400a0410807260001084491c880400d031040100420408200800dc2c800c90ec0800210410502000393160210cc9950200b04264c0214420389400a355841a19ac0040910832d081101b10900020208a04080300491c220052000c0011081084cc50004326214ad8015932000e802000006900041c8a602261061040000c270810018182804e98400420410b591080a046810896c498041100e8840042100210046540a060c281ec80200960000083fb103904011001ba4084011931400280409058880c8816ade200b090120114024c461902e303c104088e100803c8189892881200388310893c0040884509201e21c00011801108088e8084f0891008910e3018a810000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x200100527a010050112819600b8009800080c22004e18f510022e0000267016118924d40089820014e04aa10f02a8880900016032b000004024fe0114ac210930002141374000801052560a047004050986b041c60a00102b4c80227080a980a2000111100ca15428333901010001048004889122273008208000405238840838415550200c844939e89004010000e0041082e0040193149044468100800488461a44f22910804ad4a0c122085008903000a210630010b8a9120002260a111661610000101804f0208c9081004c2042009a81202e0c040801491004444811821414020dc4106a0124c2012303a51020a04301010404901098743e020180129c203080601324055805901056898097086a0ee6464c00108001490121004b92208a282c19421042a38080000b582808c20c018091d0a2002130062a81563002240081c42cd086a821220808430100c2728d9260549051098020c42020008286620181400630300900e42801010c023e00e8686400011860c801470622286919a4a418a0080010105009100e040191c122b48420e420108641c01a82c17400902101430e23000c2000105044100807a00818101090904f11d081c08240090a002449840c801840090688319a92898004408590c030014d6068042a7198080430436680980280181402a0205eab028d08024a14a8842aa40060004b04000d648439a20a024504069d100103049105c89a00148b080058008cb6121810e000c40040c58fc238041851a582810454090251100159d258405a4444401804a64c1100443840000432840a08c1350c109023213a1102009b022500a2266a8805240026710280000a01164d0a99022121401068b00804f008511611028281e822102434800052111b808466d29c020e45878942040c58010402821225805911029024b832038a0920e0148104020a104806821d0824011523044124004406012700a0b021404a10aa4d50820482018010900390030084620000581408168001242aa151000100600b040000b1712a14e00c03d3005108d0e800a020242700f222c0100e914c684300950125082a040d05184198400709180003a00088002e0000c4870010cc10c5058102a0852405480610b1944b80401a2278072120202800b8588450065e01803942a474680001068030040004542aa124000b408140d00002310806004e0048400c020902085592a84290142068280724030110012411062544012085c20b00904282010409403824828e0260e9204a0444d00d22420a010400d18102148f0d138201ca5b31080ec44250000961204220bc0a0a044344508079008068b04014242204ca8593440280000a0473200125008ab32228052206c8020442e42620484185641882810a61000010e1100441932900c0111112d010d25cd4004452048151040a0d2c50c100e21f8d18100118003840c243698800d00086894002c89d044906040045cb01051202822ce10935800106900030012aa108a9429200858a06abd0202a0140c00a00c80b3610610080cc72a100b035940060184d0811000c8a4acc608b048010c009810c912002848012081c085c479048484040c0802f0080411050400021800623861404204801741a0ac01c130840213821096a241c4c0103804480504040008028c1292cc4b0a2230714009830c4000130b0b803e201840400a1380480606300140c02330a0800202118200c84504950324d8a721804061080822420ab0859a11c0801220063540aa300642002285c480c01821880a0d68000080e2a104214c1a0a288224e90042404940008400193133b82b087480c8b50404d00d501264030086021ca400c0203e170c8404901040406102820452e062402192402b0411d820141420c40911100449400810183a0240ac80210219004084988207900c0400004343344428322000244a8e840063042280060488050822418295a900844a27912c310890008040b111049464c01003a084100380004010048bce491098020555410e08108e2501000082080672224488900090400040404e660a154298044440002280ca80872200996a04002831c106b0c85010071028352504008001764142000648421a94403f9201000006a603400048088aa07842a903940020c880159248c434073200003a2004578c3900221808000c800e8034c0a440500402f2500400200000000000000000000000000000),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0xca0a0a881ac048118f3280d04131190cf06e82c6204468c00944d28090e081294000110240221010014409093100c44055209c5c6886701424803a103440d22170002010d50000860000c10430014501100088080121802492808404290809010018008e18821341008201c0814000881319240043f211d016c848143d8203a8138840110b0b80075c5b2005c008ac0b150000002c008108539100008808c01ac523acc4444942068c6980c009a012092182200060480048022184214020805a132e68e05c4a0c209600662038024801800021420000e8542140c804010510680022240dd042840993a984a1c1ade8c0018f29610c30008812adf50601028d429d528414419200452182998c0325444a89ad48e292000109a8450065622802c88402f01215aa813912821097c15080650993a0808000000024700020681494c00102bae04050709841c00926acc2014e70390e25e45078101030b2411081828910008040001280f5000640401804086104034204a40802009c001240213004ec15a48480d8014210665a0460ac281344218f04541e4a560013f010460a000001e468408700461800202042800a600889420088002c21100c00008008c2c005c1104001024f0000081148050021081460a082a624a4182251f900b22ca8120510906b04531b648044c6865051544070200083627daec9940b005085028801008182c00494010410010182121a4051180cc351b10660b0a1381003c3097a124e92c08080822ca9008435c8981110109064e2614c5990405e0ccb0602201e0803a8482a44141c0649ec055142e22004d2e0c09220065580218ea911ccc0014000058440c4440082204c418048004000141102494b85440042004a20004630120484028470a6a08e04811ab6d5904b9070a00801a8044564d60a322839202222004500a90c0080000003523088840aa110d4158007c122d60c11d49028820120010548604024103450210400008360046ac98100000a4800180000a02186a108131806010445e68212859c3500300042140120b8000510860810461124c8b9814300c44961693ca0c08a00050500881254d00b1b4cb240184a00736842009408142110012021c8418180040a0c62098f10100483ead50090191a01606001200c01a141009042013880800184080a00a0000156101640180260150041284000050181400a441088124460006c160080c0406910040000604000202d1054103100182b12a0080104040200002ed000001150210180982000098004110c1010608200ab0041a8000840a002060900e003121c80eea0c0046696063860214097248112e0eca845da0804604944e28b0c20110908690a344f08901985ca090100200934110205048402430000b33a3820b588042280004885340c95520001050000224081805080441a1150a84040800900804001c004f002009241b0020b291009088001040240590018180e1a003381234082f050851103ed03802385e80211a6882c04b12aa98229081043176c23249054610c5288e82060a04086054281829e8c8e480023c821512193a1a180090049aa14387c26940b1052121a81c10f861909800820c4701540479c8801fc004a0825ee6810488cc49812289a0080018c010021014008040f0288440e0c88a0105304f42a7220c184ac283000c609012044180001a8830a400080180800013002020008394810b000583061008701348099000434492d5a0aa2cda0089808000009120101082612411044713988896e084aa1c4a4800021027844321e2700212e0018601080a6629a3d880000808009420828180328aa000a90814108184dcb083d8a442202c2022146e455000e2080011490000b01200001c42904002404040400001013888246c12049c2121000d918a4121054212ba043674ae81082466c8b01285190a9996080021082040044a08800806061410189102040420c008106880881021190481400106000080300a1040908031180a404a8000040271c20001014e45041400122000200490f00e020c112448001090008000409481cee0b204201872148a0bc0289b2004240100811008110016503220900000005088080300e013000810c0a45c0136022800102022001141001208d04418e10da60c7e9620138052022501010490189bab205a40492381062280181d15388392282484001a4193251000ac78b6b080a004002031a04001210118023008092040200e9300840a110a401010800409048a0042633da903160502693c00b46aa723c8c804160d501a081a20010ca00882126216f038800001800410000400034800803040082f0200164011001a29100a2c10047c1598440d4244e1109b09000ca084400a044020a0000899114040210c022108c0e080010121015022010230c4810802020009308094a011000501002008004152040884050141b10101458011400004a0058001000164103280afd0c096056088111443224448011df2300113001008509000801420445010082c055b844059838480225c458c25810a45471a0020000000121b100040900980d801828084302c50090b9d28e2a51410850a3200100142048042200444700001080040a000300c4000270808c65443e2241280054080a0f218e015a42a05e980e00a62148292008f4a344803ac8c62826211808e9b7043040090b045c20d8080301080148a4004020010a00c02baa30d42642cd087a8420218100e1a048a210202c00403087c0110182080100811046004980092008040208438510010100000000000000000000000000000000),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x226180212046900088880b922100a82808001e1b28011534402e043201000491924ac50a84a00160010018a18110a08014c20940214091408a1b02c04442070040141002000920d2720a200368202f0040202e02820804c2126800121d1ac6004a0400084228018400805426a888d8240147080920004044408000b593806c91e310a0084c0a2c640441082a08280040b085140441888c1104047000c001108cb0a38935880002c000a1a9211d88080443011480a50838010303144012d0c80105412020000200108e3102400da4004932e1001a83162c2180000889c444080404d901505831e080702480609a50400401020100e8219442450800a360d49000002c010c081400002c9724038141980120c3300912a13040c6ca89403e300008010282804050b14186110808a0a981401380604811c9405850824a32200880804d24c8c00802400a008009078004203882820443411770002802050688070230d3500a02690304810698028034445a00203855845800230c0220012391088400492106c60d008c6940185694420c94090034080400e200a00500094201448580111894852008920d1360020220050a4018260c18c250548454102604008a4025c04050402168016320448406020200c894c028924221043b8402aa04400e00b5a82600282362481081402c086468008000f46024988c112000c1b0610240e405a67285026448200002065045c5200b14110806400808f60d101800000213b358681281040012104408014042403406410000100099540550a063b0010a20c841c20230419200c061218021291001320130c031591990608c21202a1010020214a230050201792481a0000088034c088040642a0920005219042206ca089022a012c6300082130003a6018e813042204808180146c009a0841059106083068019101158198fe042802163040011048000021004a02410b841509a108901c0910814310447244808402088286803811804009025648102b04020c4902009a0c02220402809460100a2010a6c50240127100a0440108255742505000711290a21090501052078f4040128c601d180028000041000458e002814d01b002025a204200610a520148482e0002a1188102a9118083120094902402c20008bc0f0144b08a844404e8e624884218000000804a25206014418002080c10c82ce401858021020a40c2090069e4006ac00482502083106010c2c07d32800408190000140404cb100c20863342214310001493028210c00b9a20481050521053109c8001c21490280c14b0002101082642086035380400006909109904125209821484000e01d201a041680400d12801d110020018804022a13980c028d8420000128a80a000980327200136221b086008e009002004012abd0080834200218030006610004d0071341654920400c0051041030081a2009809a001018e0e40010500004a1012033814e2a80c110950202ca0201608cc00163c04878a80200520310264b5058451000105c0092420b08c22c40800002002c88610312c78010758a0078b1568000000c202006d090f0860971200052143805030094080517882141028850422445916400825c0a28181088411a02809040002118889d213881434320c888141304acbc020060084802582090814081855724040047c4850201290008008212001d384a2010448e2008100250620434120800192c0077680a1820bc4001106007220210c62310220842c0a042800a29000002818c0c0a900191c6054263280b292022851824909100086211862080a0189108041a540401400e016c1041014c2201040891041c0ac0101304519007280413154055480c2900080a101181c12e0412208a1284840123854a438a0020486043a9e8000060412022e02228050014088002806d18101011e20204e22205ac500a372000484008100c798205a8002a28522140c2017800248e5801188040222c62886e070964040402a98000605a1008807140006a3a2020077803060008048800c48e1100c406440008024c51000420f8f52400060c0000c04142c492c20c239205106a809101c4518006848e2d4102240004000724c6a0640482040b0100f82500132040608118002811000044062e8227e40c288162554200118c04cc147014009001402580410806080224c07603046131805d201988256080106979069448200000a08087641a015208d89800188cc0a0c008033400d142c4200006891010401011258222441f800810d09303001c108010202158458e8050200418402150020400570161411800188922900945120085c202811010b70426240020a28205024014c0530346408248240780d812242500608220b2100088b04001214adc2c218200004208a2a2441e050e0391022501501050008230600018110960036201200005c284239864c0a0206c0b008460016421a840042c008041866520442802021440800080a6a53010000a2183d44004025024c008e51d152821d0b808902983809424240500129004850031260802b08ac0000425c061030006212210902890521440448814900c8808004008001864b8888c0291024109d500088024281ab030829a0000a861a6288460104aa60a730c00a0c108c00207020a102a062000120d00a284c0c0988e0802228494211401100840d61006315062c0c00650498240141a028ca062a448205440010868c09288580864244801d90602600008415241142ac90408008a6800010819b001980402e05d90318800400130c0a890440600112b040813024200138c0068b4400500401540126899c5a202ac00042342200051800880643004e40990b44410625b35001020005501441214081a25204a30b1619301000024414d2857000a880400c09c4806890498e20829710090a000200088018cd01020490860a88500d0c0c091000a0e02006cc0552041220b740530022a273a784a132c03fcb37ade1a31baba),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x1d331d020186087c0160282042021800065de41436056400902005205a01005540a08c028000450050904240246919c00485c04145d86004ca3450084450c888810620120200006620050826006050001b1aa8512084c0003180a2080a4ac40000c6018e804090212b04303000009109880a15022147364c44c0cd4782520202414910b46044082100601128141c41030c0630960702865568001000880000505a380a2266018818700200d2b7006006000216609e1a2aa941010000c5c00000001685a0011a12a300019043194058a299116008b0822092112000800880081a06111620489c0034200880a829a4868191512202405591236018010040b0c2c02748c34809436cc0f50090c4120030081040a40872262c0296605401170008425000e83028060cb100ac402740e08c88b60140005820731c826205040080203191043094c8b42020a1a1000a02000a44a845103500039806064900050c5c00aa00218800b41024041bb45e2022722208d0080008100450528180110801088430280161506912804a40190f60082220280000000e5900c5380a08840322d41888408c406004396010508a032610470930190d2404045200010316010012140584904406a006004428d6004180008320853000520604067210224b218740a2001e1420122000986504144001d0d088260014040e440418100090422846c526841034f8800d043c532022c1b0000002020024c88603094294c1082104403c5143400954c402231c4020021d0010010802911808d0260e00400908fc10105211c02099045052a2446900402c500128070410004a0010322989688013a002528343162ca00119c0400010df0001ae01300228541c9165e00124190203001020543c0f490810d038024c82c2022983004105c38100f28ac700a0822494004642308092231085980c0028891000102a0a05040304412000210400642401d4d1332002205000704b060000026c814845608001902080203b024480a50209010e226050800805171440455210081010d498109823014e4214220480c0450208b4241e0000c404a008a00c8c01a2080c230100c23480110a0800620910180a140004102ac0483108e2120156f08a09001290982a110220020200800a0c8001a06113921080129309db0190009014903b4ce005090188420321406820f00b1044020498106821656a00c0008600600088605401041c002d0ca1441840004820488280000052016c9809520880031a286040c0806702c9a40040c00a51100002502820100120e0a0808a498a9010096008380110090064348228204e10a8d002602050541ab4220527300481014040c18602062140400884c010000e98128802030520f0440048842c49540009820d60351201221000a94a24206201d0e2c08860a7008408002986aa4382242104315e20174a19300042a1008a0100000144004035406414102092934205b420113004c2c00821c100007ecd2880820bc03e818c48912cc14006098892848040602adb01c011400449104a8280c54100220e381605406208180a001207cc0020a402a002388352822461a000811014620810000182804020030e0901d5c804882620649084a729084930232089009d5c0483860020100b0c0000408231404408002c31220a5608e2002a012820019f02400280c08230150340a382200415180a0a9044910014401c06daa03010090a488c83001419a448918c0be01e820808a59bf000041c20801a19006440296d02164a482041413015601001140000000288042a100064c2974023d4610421220e12ab0ca0008108072830881a385c0230212294a800422402456035820c80015491a18890011078250602008a40cb80004019088010142302030c181014040900672502214ac1505020320058a8439020a209613004904400e0803480404a8c928808283824004020a05200004452801810012c9a073008181030a2c60008825480c9b4025000000a089020900010c1142985a001c1040150308800300308001802b53420b040c902011046007820b0142602108c0485003996e0494048004c06dc864a4008424e44302c000982a008020200220442a0c84a400482887b540242388460901aa04100014280c04482300082844009621804062180822c01898028802901180003c12168820510180902214211940620c840c9584040804255101147450180085032238404820528091206e02008204c000835109409b2000003069070005022002664595c0121300104200024110601050282a040004488a00180cd08462248086203100149220828071a8a78040e1d0410060ca2021a099200e05840849781e1502040060204c124003d3449c150a2006403ac0007d84000101cc40029a346160a52002e4009b48ca26040029000410700a40051a0100431122a505104c8201c42504041f88480104383205880c44a0084004005c2002011c60201195480161451e011042084194a14861308992002020000006c1a202651e1058000f960410b251b10a210480040c10113810540032088585c0011410530c80022402141c00228170c2692204273010302500065092608000c100358a11003002b0110490d0142400403460400025101012584c064871003260288504034e1003011881088c15a2621088280e51804d380000000a02220803784c012900a44b0543400a0610884008440040a50510040800080588222722023d16ec501204168008c2002a801d1850004930300ce0005604510a91280020280042c28202068994861044c6020080105023209c67020d000140368898838172011a804698300a060b80052108007440150334a01a3227081281040806002411848057819b61480961897201a1868100400c036244d50120224544c0b092ca0a80880216001c89023444302c48008800800244248220868803444ca28d014c6104c00062a42c4002d0b400000001c1800040414aaa2c3c8334200030030076ad8020070c08c03322280e2d050000088000000b5530a0703486301860411c140a440300420811031684494120202520f15981911936714220542808c84480000606106a42848100b8c031800011a928082280c600019082450aac6c00050300320850023300000024023040888985110805162990030dd15101d09001cc4b120121048500510000a01082815500402d02500204801350361413dd30000c2021020a03401f0830c0205c665e58b036d543de7d88cc46f9ef0aadb03468),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x4027285403249ea3306b40c4062020048ab06004042600c62000d420a0400280860005428800204210a0481821002400d230400000120cc0484784191089cd280e101a920ec88260a01088400b8c047100bac0e80ec4f2401118028c18c118f403214431a406a3647851046342003114a0aa480408dcb700c801dc06061100488200c872080004100001011c083155810022e1140884580b224ce284a290101400e30000c202100447000021c0121405df8e6c2c4499089680009a00000ac014d23028430186210808200040840900000864f2801050086c455829208748029d8112089000010200a708c00518602002c6000104130050212224080d04a000800080509060086000c004fe8b4604a152419802a246f004012524020022042309008044a09100c1056298111021088400402844501120004000e88d01001005102a00f4080104000018800108072a064580150222032948ec426af4004821104410040102c02ac002c02024140910841090000003000802bc02c02a18c2000000410aa8a88a000082401940000490158d261a802000cc106a9206158224aa006d8822a808ca0000796625c64013c00896a5108006981800030a80440049204140026042407cc083001041d000400106828080000182317b60425234227880009006b1820958104060983a018272421bab88687002a84101106440410660c206b8b40107b40432d24c4012680d3006468700dd010006040a6453a924a051103554804800194000081120001008414202011814249000240c092018402120142a011a661046128200b44b2136a0169101c33d834212499000010384803c98a15a0834021192402043200e231c0eda1010b053c101c00e663d06090050821946a86048c1c96010522008a0644372814524e1c11f03080526601001400500c4000048a222808060410009894018840002100026201418844429c217220c000310c263704209a20416f10a118eb94c00a48d08163481f4301005014100a041041441a20121001081440500a0a04003c808d0140c48c0109110931b13a841954b823c98ccc061842c8102018252205502c2c04422c24a04112319f8982008274a011921e0610108922a4c10c0144840b090aab4e20018b0411012c92001980008010580001816c810272250081c361c05a41548402544a20000200a18304298108d5a0008000015032220b406109ca83128a13c2480243560800704c0910052431d3261ab08c000a444b4810241088048c5003211021221009020440116a08811e18a858253c160400284c41234512006211426104420003c132fe454872901000009020724102e48008cc000080048b058c0342b8b600200081ca0c04953006a3d1c480342000000120080800204806bbe0000c80202021084a50220110c0f0c000001200400900e0058411820a00002187000002b92140a011080009908080980825050411002460000098081061490808081822151004051c038107aa06406a00ac24932032000d922000400c14a8a9f8c0e00680ca28336e80482a10680d2011f40d8da5620a01d008122021ce08200d4032966285aa0279810450036a82241689020402018e38f8102e028194a024608104204200038014810122184102c008008a3250c90e182e811408715e94035012a618408a0c60a111000040000004110504024618a7010098a78704d2982026cc011002410381300c1410815080420940410001000092418401300a5010820c002c0130810300091c0430200808097200160060302000080002410000419313140810101100264b0200191454405008190508022001a0c08001d3488a972065a18d002014b1400047041220660308831c549b910c4412c5888044844440746d208629c2852500328ba0030105222628a609060818a0066025352a7a5a14001652040304350c88d00006f408f0480f888800103002c2490100000514c018028668802042550e260914841b0689a005165d10140c400009201404043c420100030a000504e1800a00115001001800089408e0034155000c18642184906e6c02404a10d24d108b180121802044e094000022007000d24d20000005002120201406254462018820140540000c070730dda2080800046bc2400064e42e200280581804a0000b0281418800024009264c4f28b00141c8882084800a6650a504934084008084804280218280450042521230100a220006486044404444621a0100208008290201406300c11060902001301000846000000094280a0088800038c0102b88c010181341243021b8448910505a64220aa490a48c0032002180009001298010102c88c100285a610400001260800028042d80112204400033b888a0d1212da80c661d8280409080804054601074125228a8a01a4a954ed010a0044c0a101100001020021000194062ed4000888202911088110200420c07000048d010000120404010860210123020704c8511200000000000c93412e194800201502802484601280406020804882124110c10020902820005a3c6a68109349069160182c43800b007a9b460c5ddc1000a0b4020822700c820000029111108114008885c04001324040029e002480324040c1004001900001498210200fe1081108000884403482000010000c0b340401504e0288400108000a00a1260400428118021891d30538312a008cd8604d0035303014f2a4880110832a008449749850a6000040c505824c200a700001e11091000004010040502580034090064001404914910040ca42574a00c9a01d40e0011d4520882881078c901014401458f4855515108a3180c0000023128453047d04c6113c3306202d25601402a008014054002a13020100210c40448c13201a823428020474ca6c1ca800190d8300dc4ac28209082d9111a342048095030183a2c309880ac0e0530344b00129294034002040040410200301005000d0083f1582049a03803789280020a99236431208a48a80449381016a2882e291c052100183188dd08280024001c8045808880c848280401120560f29089e05021ca468020721092800126094e18784080010100090083000400112143e87468a80108e840388a8c400706a06040002000600142005a008051a8082041510e38b8508308df010241a80149c22c3a080800098224014b080014c02800960860040100004100244290862900042080004244811b012008008900b0001b0c006a100804831100000004a50940088504012001880085223c2b832028341458400ac2252c43949201509c9c0c655041841480a111206c152688a100091803210290a0022020008038028222094f5488cf3e6f5b41f507d2509830ceed50c),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x858544188c40da110118b04200002c850242081e18481100a0389c320c8780006000a028220099c180c2018602400808989808c810912a608d120a7057008869e0c0104a00284402040810688104145198000c0403424508261a450052411298ca04480692120208d0340946008150010ca000000404a359249c0ca104425094404894000011c4d402035598804286088802408b516260e82a042015d4008101812a820d00048802b28442b03084284001b0c800235020e21200086070981088c31140c190e120008848833002b002000418e4104fd0201065920a020472000980012042000e0c19c01db0002084c005a8cc8b0280c340816382842c02040a210302c2011009c901040c885180011a61600807ae046020190ca804604100c00780101ca4804cca80105024001300c009918e51100c1003c014824d2c01080124000a19080c152e05334a00008a8652010006640a5232811890102000a84a360c9443482a004cb70b8420102160010140883060420826064040d0a42004372b8012302350202100ea112041035092b3821e48a00001912000008007312051014c8008246920804819842024c628601822c01040150f80c40835e1240c009000111a02a2560a82c018314002110104871502040802100bc26300280300935401f6110242104a1001020109202098a21280100d613403b0a812493124400e15a0b010a80908802902810a022020244000c2cc00c210a230ad60010899646448800001c1889a00301804d18080ae4102b1c5868083808004b0902a010430044042157410ca580800000300a0101002895a0a6c78a0584248e7060522106c802c9086040890401004210039801178a0cd400f26024a100202201120010543800584c88816022000e21500580026ba484403a4204401180c4c8d281a141614000081002da0940300c19c292810058e942120400075102fb921a0801416001140000e11090010130049b010e000e42140200c8210020292a34d219c1506c0150e3200c2804028061404510100e0e4209802a063208000000687284290142b00084c068c2014d401101970089c00e400012b000c892c10e680206006800a8029211830423a00871081648a1112cc410a340a6c000000c81554520000a0814240704408c2049a0080234e045e01021aa2040190410016300e30b0812420c4403014a34020104b088a2115c1046420018e9404c8820900002d102329128988984800110100b8401052120e8082321180a1c24100ce0043200886304222090105348ae0480061300b071000821208a34e0120412468232810048e4004204731011099800020ea06020892688a340040899cd442586c08110400022851004e10301401711303314100d1112a080031650052004104048b8001c300211210433d20044c2050a3341184066008188606a9800204d090047840204922810720c20030010401b00d93480c26402c0068c0840c480081008a0e0a0e1c054c60a000241040b6206d24110493248c800ce040802122ab129623d4400d29502a800040120040000000a100008980088090850c01a402581e5df2809c08060022940240a50640e619300350204052004182101108401d459800e88128a4c092204e204328064207158c101001205008eca0000880014e000421401180200815c69606285ce00082361800025388011a2b81410602044399435483d06030300080f8c00480019018a25000010420608219800a0128c224e8821b39044810106950030000c022081012b884c07009ad181c208aa023009540102a0b300840801c61811040825114c2011422802a624b08ac140014410100d091140882090302d30411638830300a081086048f021920132080842a8220c1282802c24058e42a80214400935108c500800042a18a28c2a10000805188456480114200aa138d0121a00a0a418220aa10808264024c20789030840828060608e3441065a0604820881444858040411400141a8869232a00a2144021944520810440c31c00810806682a040154806202a8821c0c5ac80701908ea404082201800060054b040409104e6c208b92218a402800cc20830210400005228c04c00090018f808006060305e095614ce11020304140ea2c4008e520000c362080039d0a3034b1d4080200c4014210003940008800029b88050240040418d47021300a610239022481928a408b800cd15c0108440420c1002501020560064c33813052812014a20030081c80a7dd3c0d2012c0185084808800c8800042800000010024010000aa054a580115e234a46aa24200810398009892649044125b023681041200028319501c38283828804080091810818b001a0132180964d806c01040060021827040a24902010f100485902000cab0308c08033010c4166285021910025e610424420061c000e8901041002500534600082a4445804146606447401406043900450a20001044081b0d21159cc8810016288b248820302b820000cc844046710210013890040a620b124102403962882420800470680643000903a896504048222106308802610039804121c280c4262080b8242504010e80404400090c88c8a44a62045a00004820899014b8c002131041d44228886904020162940601118212408686380634004104c01022ac20403d10396200802c9021881107012140828000251554098000001b2816284119a4442893408470802e21060c424a00a800b0030200b3841a4898006a400013801c88074c044015940218b01908006a1404a10a70b0000000826302a00c8213838040451014300a0100a18026385401b0541cc25962a4a0200420980201421380038406c9006404004844380001440034140082c24efa04570001024214b8d0040a4a1cc180601482da004080001434142c0a5899180c40110212e011092eb2000d00542380022034088990d000e15040024402202004292032780159828f4400ce004210040104881030849a009b042250307389210d028f1b282d48a004040280600000080d298417542101100610402a0486900080e080b0d1c6a0413a8080c5900c06002c88c1c000008913134c8840035a862284218019a18001120202202840a04a0088480a840682d43801124649240a86e01643580400a4228c82024840204004290421204437c0156480600a006321e8042008102054709040442001460c01a0a83522a02c44000480181243d6081180f854010401a20c030a31920210cc0900824b1208009940450246700080000244c00002893c20e6a485604102442b8042020562062400ea76100212858101303208210306088140400342040210e87699002a0961149836290a800204048c40a62528133000402530a880002966503a5418084c2800124008401a59209401e00418044538c4c80180640012050400a99900929c0400f001804103100a984c0203103af00803432c4000c50898104049c8044021a060422810201a10a0e340816180a068998ad00190820006dc01cc18380021024000c8002710202824d3040205f904138c10002006a00660890880024384c181446188840c870308002423820562000986c0010a108606a110a6a00890005820aa40c0408015d402102a0b832345688120088830a1008cd560201591c400001489011485211042981c924d62901000000298400540803148160588202424b00910298ca4412500512c32085121601018000cc51410408b04081020110a0029040183cb08807507282458832a448409880c8c8808012030c02180c1cc80220a0280030000f098261c8e028044090c3c082120509a000021068c40442d81188c1150d080000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-29601) 11200 1590 38160 256 classes (16,7) 859 817 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31649Form32

namespace FusedCofactor31649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1455451840) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31649^2) : False := by
  apply PowerfulCofactorCharts.exclude 31649 1455451840 178 [(-29601,11200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31649Form32.verified
end FusedCofactor31649

namespace FusedCofactor31657Form69
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1455206626 (-22135) 22632 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1455206626 1590 38160 (-22135) 22632 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-22135) 22632 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-22135) 22632 1590 38160 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31657Form69

namespace FusedCofactor31657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1455206626) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31657^2) : False := by
  apply PowerfulCofactorCharts.exclude 31657 1455206626 178 [(-22135,22632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31657Form69.verified
end FusedCofactor31657

namespace FusedCofactor31721Form115
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1453248626 (-5271) 31280 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 1453248626 1590 38160 (-5271) 31280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5271) 31280 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,6,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5271) 31280 1590 38160 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31721Form115

namespace FusedCofactor31721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1453248626) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31721^2) : False := by
  apply PowerfulCofactorCharts.exclude 31721 1453248626 179 [(-5271,31280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31721Form115.verified
end FusedCofactor31721

namespace FusedCofactor31729Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1453004339 (-30929) 7080 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 1453004339 1590 38160 (-30929) 7080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30929) 7080 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,6,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30929) 7080 1590 38160 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31729Form20

namespace FusedCofactor31729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1453004339) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31729^2) : False := by
  apply PowerfulCofactorCharts.exclude 31729 1453004339 179 [(-30929,7080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31729Form20.verified
end FusedCofactor31729

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table31489 : choices 3936 32 [31489,31513,31529,31601,31609,31649,31657,31721,31729] #[0,3,5,0,3,0,11,3,139,37,3,7,5,3,0,0,3,5,7,3,0,0,3,19,13,3,29,5,3,0,0,3] := by unfold choices; decide +kernel
theorem exclude31489to31745 {b k x y : ℕ} (lo : 31489≤k) (hi : k<31745) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table31489 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor31489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1460377911^3*31489^2).trans z)) limit
  · apply FusedCofactor31513.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31513^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1459636343^3*31513^2).trans z)) limit
  · apply FusedCofactor31529.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31529^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1459142488^3*31529^2).trans z)) limit
  · apply FusedCofactor31601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1456925296^3*31601^2).trans z)) limit
  · apply FusedCofactor31609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1456679462^3*31609^2).trans z)) limit
  · apply FusedCofactor31649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1455451841^3*31649^2).trans z)) limit
  · apply FusedCofactor31657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1455206627^3*31657^2).trans z)) limit
  · apply FusedCofactor31721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1453248627^3*31721^2).trans z)) limit
  · apply FusedCofactor31729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1453004340^3*31729^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor31753Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1452272093 (-21385) 23472 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 1452272093 1588 38112 (-21385) 23472 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21385) 23472 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21385) 23472 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31753Form72

namespace FusedCofactor31753Form93
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1452272093 (-14455) 28272 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1452272093 1588 38112 (-14455) 28272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-14455) 28272 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-14455) 28272 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31753Form93

namespace FusedCofactor31753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1452272093) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31753^2) : False := by
  apply PowerfulCofactorCharts.exclude 31753 1452272093 179 [(-21385,23472),(-14455,28272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31753Form72.verified
  · exact FusedCofactor31753Form93.verified
end FusedCofactor31753

namespace FusedCofactor31769Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1451784442 (-16281) 27280 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 1451784442 1588 38112 (-16281) 27280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16281) 27280 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,6,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16281) 27280 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31769Form88

namespace FusedCofactor31769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1451784442) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31769^2) : False := by
  apply PowerfulCofactorCharts.exclude 31769 1451784442 179 [(-16281,27280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31769Form88.verified
end FusedCofactor31769

namespace FusedCofactor31793Form47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1451053731 (-27375) 16168 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 1451053731 1588 38112 (-27375) 16168 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27375) 16168 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27375) 16168 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31793Form47

namespace FusedCofactor31793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1451053731) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31793^2) : False := by
  apply PowerfulCofactorCharts.exclude 31793 1451053731 179 [(-27375,16168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31793Form47.verified
end FusedCofactor31793

namespace FusedCofactor31817Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1450323940 (-30135) 10208 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 1450323940 1588 38112 (-30135) 10208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30135) 10208 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30135) 10208 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31817Form29

namespace FusedCofactor31817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1450323940) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31817^2) : False := by
  apply PowerfulCofactorCharts.exclude 31817 1450323940 179 [(-30135,10208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31817Form29.verified
end FusedCofactor31817

namespace FusedCofactor31841Form79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1449595065 (-19359) 25280 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 1449595065 1588 38112 (-19359) 25280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19359) 25280 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19359) 25280 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31841Form79

namespace FusedCofactor31841Form104
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1449595065 (-10209) 30160 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 1449595065 1588 38112 (-10209) 30160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10209) 30160 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x14080001f48714ec065914008148101052400f348b21974542420432206e111440429ce68940c300c8041701013540ca342818a1802804091a014148108256780cce070084000b04a08333022800008c0e046b04604107209e010051121a00a284620060148110500930330851c0d70131c1080761a72161114090b80e74053274000942002026b94405a22078062d2045600f47a110d4c58e200478d851412209448801158436190000220000518a00d142a1b8101a8d120c10308f468c5a04c2b08b50b6b0001443609925a58102b63c003e1260085908200038484242250202040d23001042024c04121298909900009a00813081c0868400102a0d0182b44701307644a229080cd200a8442c081414025040819008aa028008018860029c3d0440200050260511ac2868100ae40064448408830562012200448a02421180912224001404c94a01199432c3163480868b8448434002b601600041280158b01366630809a1b83a18842100a800300e582ca1048193813510040828650c20294a00838c192292e4c300430090081003101873050800020142411c821218a82202a04823bc10401204300d68000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10209) 30160 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31841Form104

namespace FusedCofactor31841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1449595065) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31841^2) : False := by
  apply PowerfulCofactorCharts.exclude 31841 1449595065 179 [(-19359,25280),(-10209,30160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31841Form79.verified
  · exact FusedCofactor31841Form104.verified
end FusedCofactor31841

namespace FusedCofactor31849Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1449352310 (-22601) 22440 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 1449352310 1588 38112 (-22601) 22440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-22601) 22440 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,6,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-22601) 22440 1588 38112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31849Form68

namespace FusedCofactor31849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1449352310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31849^2) : False := by
  apply PowerfulCofactorCharts.exclude 31849 1449352310 179 [(-22601,22440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31849Form68.verified
end FusedCofactor31849

namespace FusedCofactor31873Form92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1448624655 (-14945) 28152 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 1448624655 1586 38064 (-14945) 28152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-14945) 28152 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-14945) 28152 1586 38064 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31873Form92

namespace FusedCofactor31873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1448624655) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31873^2) : False := by
  apply PowerfulCofactorCharts.exclude 31873 1448624655 179 [(-14945,28152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor31873Form92.verified
end FusedCofactor31873

namespace FusedCofactor31921Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1447172081 (-29329) 12600 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1447172081 1586 38064 (-29329) 12600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29329) 12600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29329) 12600 1586 38064 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31921Form36

namespace FusedCofactor31921Form111
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1447172081 (-7279) 31080 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1447172081 1586 38064 (-7279) 31080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7279) 31080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,6,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0xc8010a1840204a189145490a0300283462009100a300419005280a0200c808440ca80604121a227018011460d04604a04a202006b100c1c0900a120008b142c488081058a20048207a2d0526004004791906080730100019428329162881900402d078824823208212120314140440120000d1c01a28120030018b40582cc0161891a0080a42089480310014c140c0200108a446310404206810428cd044000044440500d10008b434d5682099a300050200a3400228c1a0000208a6116184048808a00043a022101402c0580851020241026102602870000536a230a0840d780914c2081411030bd004308a510124e14084c87200842015830d2b61f0000400700002484c800680c110a020fa43100114222c21301a84128808ea440d1083181c226a12114202118144848202882490210a6470201d201c800121c45332ba0020103601a044180058188310120b48024d2000000b5260604500f0000015aa8029a03402101a04008c84314816005130aec11008010d80102a49618040819824002848d0116022e240b4018080198c111039010c85320042ac8b41181308c60108000614a08c40140404ed1800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7279) 31080 1586 38064 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor31921Form111

namespace FusedCofactor31921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1447172081) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31921^2) : False := by
  apply PowerfulCofactorCharts.exclude 31921 1447172081 179 [(-29329,12600),(-7279,31080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor31921Form36.verified
  · exact FusedCofactor31921Form111.verified
end FusedCofactor31921

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table31745 : choices 3968 32 [31753,31769,31793,31817,31841,31849,31873,31921] #[5,0,3,0,43,3,0,7,3,0,5,3,0,0,3,5,0,3,11,167,3,7,0,3,109,5,3,31,7,3,5,13] := by unfold choices; decide +kernel
theorem exclude31745to32001 {b k x y : ℕ} (lo : 31745≤k) (hi : k<32001) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table31745 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor31753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1452272094^3*31753^2).trans z)) limit
  · apply FusedCofactor31769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1451784443^3*31769^2).trans z)) limit
  · apply FusedCofactor31793.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31793^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1451053732^3*31793^2).trans z)) limit
  · apply FusedCofactor31817.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31817^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1450323941^3*31817^2).trans z)) limit
  · apply FusedCofactor31841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1449595066^3*31841^2).trans z)) limit
  · apply FusedCofactor31849.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31849^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1449352311^3*31849^2).trans z)) limit
  · apply FusedCofactor31873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1448624656^3*31873^2).trans z)) limit
  · apply FusedCofactor31921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (31921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1447172082^3*31921^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor32009Form125
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1444518461 (-759) 32000 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 1444518461 1584 38016 (-759) 32000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-759) 32000 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,6,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-759) 32000 1584 38016 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32009Form125

namespace FusedCofactor32009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1444518461) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32009^2) : False := by
  apply PowerfulCofactorCharts.exclude 32009 1444518461 179 [(-759,32000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32009Form125.verified
end FusedCofactor32009

namespace FusedCofactor32057Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1443076151 (-32025) 1432 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 1443076151 1584 38016 (-32025) 1432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-32025) 1432 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-32025) 1432 1584 38016 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32057Form4

namespace FusedCofactor32057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1443076151) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32057^2) : False := by
  apply PowerfulCofactorCharts.exclude 32057 1443076151 180 [(-32025,1432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32057Form4.verified
end FusedCofactor32057

namespace FusedCofactor32089Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1442116609 (-3289) 31920 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1442116609 1584 38016 (-3289) 31920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3289) 31920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3289) 31920 1584 38016 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32089Form120

namespace FusedCofactor32089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1442116609) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32089^2) : False := by
  apply PowerfulCofactorCharts.exclude 32089 1442116609 180 [(-3289,31920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32089Form120.verified
end FusedCofactor32089

namespace FusedCofactor32113Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1441397999 (-30545) 9912 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 1441397999 1582 37968 (-30545) 9912 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30545) 9912 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30545) 9912 1582 37968 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32113Form28

namespace FusedCofactor32113Form108
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1441397999 (-8785) 30888 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1441397999 1582 37968 (-8785) 30888 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8785) 30888 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,6,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0xc7068001a0a3409880c8a048861161002c204b410940202891e60711012a1006186500542038131620042070021635388684000012a9508610869780054000a051c8c20b0091d2001c68c8848b4202100112c08d2442c200802b04204585130104d3500238640142c20891143402c482449208004cd008620640471828c81082f20401340d13003080289b050010561ac24108168a081c9011480335008d04029305668240102041c2100c2088111a2acd800e07a06000302217300032c51038692104004901cc4c820488184c04c040268166031202240108800fb9801134b14b8090008084a0804e2928468302344e2020420910384221b2801140c029c4303081031b180e260020404300c041c067808084d8686110a06a001440862b42c0994440522680082b1320008855106ca1812050245019b04c4610a00805f0500a1580108011142518a4080a80680a285a405c07b0149020540084260140a140981d102720001224e418802e414d08604250124246a004a0a09a02400a4076902609460022982510244324c07410264241e008487040880a218e080d440022c588158b4000250d45548202045d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0xe26bc94871e50b18252504600e511a4f6a18c448abf244aced11860b7d14bc1946af2b30134bb2018c0d500c86120444242312b0b1b4280824007b520c60eed9ec2a8501709050439b28260914c82d000b30e902632ef442dc341c3418037e48dd869b6d1b059502cd3f0d65049723555287eb3c240c703dc7160054035c2da3a00689908c821a32040405a6f28717a9cc547893a0f58aca6388a40508760468a990182e449b5cf90038c8026e16382d87418c220000b9b29f9c048c1b82d09dd0104e808a0c2c4a5946c825c7762c110283681072862c54d020038312880233522453814140e51225662008a460e00205951a30a7040b60a0441a2771d209b14d291a982880b90405dc81a0ec18901cfca6ee80002218c170da0e343b20098e00479d6c913a0c04cacb103708501288e129a8d782e48f1519caf470a7b2d01090262c209884c8b002e2da1d6015001471de0718121e6bf0a55562749053587e59a054d06c5b6cb0dd893f600c161c161da117ba63304b8668005a099448320a6ce10504834050aa1bcdbb8338256f0012080a16c686a462121110243098055818c026a964066a7ab14c1e945f6830c45b9a9127ea89118c2b79ac453803105252086853c70949eb23b713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8785) 30888 1582 37968 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32113Form108

namespace FusedCofactor32113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1441397999) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32113^2) : False := by
  apply PowerfulCofactorCharts.exclude 32113 1441397999 180 [(-30545,9912),(-8785,30888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor32113Form28.verified
  · exact FusedCofactor32113Form108.verified
end FusedCofactor32113

namespace FusedCofactor32233Form48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1437818329 (-27625) 16608 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1437818329 1580 37920 (-27625) 16608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27625) 16608 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27625) 16608 1580 37920 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32233Form48

namespace FusedCofactor32233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1437818329) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32233^2) : False := by
  apply PowerfulCofactorCharts.exclude 32233 1437818329 180 [(-27625,16608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32233Form48.verified
end FusedCofactor32233

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table32001 : choices 4000 32 [32009,32057,32089,32113,32233] #[3,0,101,3,103,179,3,0,5,3,7,0,3,5,0,3,19,7,3,11,29,3,23,5,3,13,31,3,5,0,3,7] := by unfold choices; decide +kernel
theorem exclude32001to32257 {b k x y : ℕ} (lo : 32001≤k) (hi : k<32257) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table32001 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor32009.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32009^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1444518462^3*32009^2).trans z)) limit
  · apply FusedCofactor32057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1443076152^3*32057^2).trans z)) limit
  · apply FusedCofactor32089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1442116610^3*32089^2).trans z)) limit
  · apply FusedCofactor32113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1441398000^3*32113^2).trans z)) limit
  · apply FusedCofactor32233.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32233^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1437818330^3*32233^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor32257Form89
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1437105059 (-16415) 27768 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 1437105059 1580 37920 (-16415) 27768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16415) 27768 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,6,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x124409600280404e6080230520207c182c05004001439102900d0c830022d010200444080ecc04e800232c9400180a00f20106813041508622ba00021a0041826248042c40462109544820240271144060e003520808323102408420c5a0e242129034c6890080242410800210b20b0805400400b81c741c1080210808a422d008045424ca0083508090b500107101c0006221220040133688420841100123961020488868209166242088b58206400504408848100952019424180103016188a02a011b88004034c08621300000ca8800c2980304816043c6540508801581411c00124c186c390c0005840441c02481a8408b208766012208090300420691968008140210240954100ebd04a0012422061c003982441601440d212223094600020258130ca140d001082084f0840e11282a510010b80040119a898094a0500260c018eb214008a442005082d48201081311048800224d698281c00826800204d10528a8040810203167480106828e806011c00012c40838184164860010ac440a9122014400705010a0182f10a2803ea4008040872405a81c10c900288825106001098415888284ae019002000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16415) 27768 1580 37920 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32257Form89

namespace FusedCofactor32257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1437105059) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32257^2) : False := by
  apply PowerfulCofactorCharts.exclude 32257 1437105059 180 [(-16415,27768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32257Form89.verified
end FusedCofactor32257

namespace FusedCofactor32297Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1435918239 (-31785) 5728 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 1435918239 1580 37920 (-31785) 5728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31785) 5728 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31785) 5728 1580 37920 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32297Form16

namespace FusedCofactor32297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1435918239) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32297^2) : False := by
  apply PowerfulCofactorCharts.exclude 32297 1435918239 180 [(-31785,5728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32297Form16.verified
end FusedCofactor32297

namespace FusedCofactor32321Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1435207322 (-19521) 25760 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1435207322 1580 37920 (-19521) 25760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19521) 25760 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,6,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19521) 25760 1580 37920 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32321Form80

namespace FusedCofactor32321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1435207322) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32321^2) : False := by
  apply PowerfulCofactorCharts.exclude 32321 1435207322 180 [(-19521,25760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32321Form80.verified
end FusedCofactor32321

namespace FusedCofactor32353Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1434260801 (-30305) 11328 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1434260801 1578 37872 (-30305) 11328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30305) 11328 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,6,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30305) 11328 1578 37872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32353Form32

namespace FusedCofactor32353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1434260801) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32353^2) : False := by
  apply PowerfulCofactorCharts.exclude 32353 1434260801 180 [(-30305,11328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32353Form32.verified
end FusedCofactor32353

namespace FusedCofactor32369Form113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1433788125 (-6831) 31640 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1433788125 1578 37872 (-6831) 31640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6831) 31640 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6831) 31640 1578 37872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32369Form113

namespace FusedCofactor32369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1433788125) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32369^2) : False := by
  apply PowerfulCofactorCharts.exclude 32369 1433788125 180 [(-6831,31640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32369Form113.verified
end FusedCofactor32369

namespace FusedCofactor32377Form56
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1433551933 (-26105) 19152 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1433551933 1578 37872 (-26105) 19152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26105) 19152 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,6,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x52040218508013100301424a8a24680c5008900462c0c0101405280260882060153022101018a2006039116180404520520620a2140240e0c0235a101123428d1000117810480114682989e20020064a0ba6000203380418000981146894c14413104904782d00a202828c048484051600e2c00012001a02d1800c00480040162461a00cda8008c0129104248944200100c0a0c208160420208c6088880000882cc532c2d10008b00a10280031664105aa0583144002c50000861a2194410004405c200051011222840680d00a021406408640824040143115b28000388104328901eb0214430802f430220a1321028724808a52c306a01084013800e0020000f86c20c058004c8490088008c25f04050d2085603210d1108c108b022571011010a21215910e0611404121228188201038994210249ca238480013804b601b020100175328c1181a001822000012c9004b4120700a206064ad00116500556a0000013100205808402c14322801a04a3088801b08010088360660408061a4952406880b1214002260040600b4091dca130809c08883120620b44d50801328600010806310a2dc8080a008c41800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26105) 19152 1578 37872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32377Form56

namespace FusedCofactor32377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1433551933) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32377^2) : False := by
  apply PowerfulCofactorCharts.exclude 32377 1433551933 180 [(-26105,19152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32377Form56.verified
end FusedCofactor32377

namespace FusedCofactor32401Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1432843941 (-32399) 360 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 1432843941 1578 37872 (-32399) 360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-32399) 360 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-32399) 360 1578 37872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32401Form1

namespace FusedCofactor32401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1432843941) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32401^2) : False := by
  apply PowerfulCofactorCharts.exclude 32401 1432843941 181 [(-32399,360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32401Form1.verified
end FusedCofactor32401

namespace FusedCofactor32441Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1431665894 (-31641) 7160 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 1431665894 1578 37872 (-31641) 7160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31641) 7160 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31641) 7160 1578 37872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32441Form20

namespace FusedCofactor32441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1431665894) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32441^2) : False := by
  apply PowerfulCofactorCharts.exclude 32441 1431665894 181 [(-31641,7160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32441Form20.verified
end FusedCofactor32441

namespace FusedCofactor32497Form39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1430020689 (-29455) 13728 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 1430020689 1576 37824 (-29455) 13728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29455) 13728 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29455) 13728 1576 37824 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor32497Form39

namespace FusedCofactor32497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1430020689) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32497^2) : False := by
  apply PowerfulCofactorCharts.exclude 32497 1430020689 181 [(-29455,13728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor32497Form39.verified
end FusedCofactor32497

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table32257 : choices 4032 32 [32257,32297,32321,32353,32369,32377,32401,32441,32497] #[0,3,59,19,3,0,5,3,0,11,3,5,0,3,0,0,3,29,0,3,7,5,3,0,37,3,5,7,3,53,0,3] := by unfold choices; decide +kernel
theorem exclude32257to32513 {b k x y : ℕ} (lo : 32257≤k) (hi : k<32513) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table32257 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor32257.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32257^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1437105060^3*32257^2).trans z)) limit
  · apply FusedCofactor32297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1435918240^3*32297^2).trans z)) limit
  · apply FusedCofactor32321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1435207323^3*32321^2).trans z)) limit
  · apply FusedCofactor32353.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32353^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1434260802^3*32353^2).trans z)) limit
  · apply FusedCofactor32369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1433788126^3*32369^2).trans z)) limit
  · apply FusedCofactor32377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1433551934^3*32377^2).trans z)) limit
  · apply FusedCofactor32401.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32401^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1432843942^3*32401^2).trans z)) limit
  · apply FusedCofactor32441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1431665895^3*32441^2).trans z)) limit
  · apply FusedCofactor32497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (32497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1430020690^3*32497^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt30721:k<30977
  · exact exclude30721to30977 (by omega) (by omega) pr co eq lim
  by_cases lt30977:k<31233
  · exact exclude30977to31233 (by omega) (by omega) pr co eq lim
  by_cases lt31233:k<31489
  · exact exclude31233to31489 (by omega) (by omega) pr co eq lim
  by_cases lt31489:k<31745
  · exact exclude31489to31745 (by omega) (by omega) pr co eq lim
  by_cases lt31745:k<32001
  · exact exclude31745to32001 (by omega) (by omega) pr co eq lim
  by_cases lt32001:k<32257
  · exact exclude32001to32257 (by omega) (by omega) pr co eq lim
  exact exclude32257to32513 (by omega) (by omega) pr co eq lim
