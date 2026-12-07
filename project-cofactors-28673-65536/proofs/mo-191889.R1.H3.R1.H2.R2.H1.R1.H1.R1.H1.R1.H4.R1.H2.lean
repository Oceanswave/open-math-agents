import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1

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


namespace FusedCofactor57881Form155
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 973226256 (-9831) 57040 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 973226256 1300 31200 (-9831) 57040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9831) 57040 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9831) 57040 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor57881Form155

namespace FusedCofactor57881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 973226256) (cop : x.Coprime y) (eq : x^4+y^4=b^3*57881^2) : False := by
  apply PowerfulCofactorCharts.exclude 57881 973226256 241 [(-9831,57040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor57881Form155.verified
end FusedCofactor57881

namespace FusedCofactor57977Form116
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 972151629 (-31065) 48952 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 972151629 1300 31200 (-31065) 48952 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31065) 48952 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31065) 48952 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor57977Form116

namespace FusedCofactor57977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 972151629) (cop : x.Coprime y) (eq : x^4+y^4=b^3*57977^2) : False := by
  apply PowerfulCofactorCharts.exclude 57977 972151629 241 [(-31065,48952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor57977Form116.verified
end FusedCofactor57977

namespace FusedCofactor58049Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 971347602 (-49599) 30160 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 971347602 1300 31200 (-49599) 30160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49599) 30160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49599) 30160 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58049Form65

namespace FusedCofactor58049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 971347602) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58049^2) : False := by
  apply PowerfulCofactorCharts.exclude 58049 971347602 241 [(-49599,30160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58049Form65.verified
end FusedCofactor58049

namespace FusedCofactor58057Form96
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 971258369 (-39625) 42432 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 971258369 1300 31200 (-39625) 42432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-39625) 42432 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-39625) 42432 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58057Form96

namespace FusedCofactor58057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 971258369) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58057^2) : False := by
  apply PowerfulCofactorCharts.exclude 58057 971258369 241 [(-39625,42432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58057Form96.verified
end FusedCofactor58057

namespace FusedCofactor58073Form152
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 971079963 (-11865) 56848 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 971079963 1300 31200 (-11865) 56848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11865) 56848 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11865) 56848 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58073Form152

namespace FusedCofactor58073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 971079963) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58073^2) : False := by
  apply PowerfulCofactorCharts.exclude 58073 971079963 241 [(-11865,56848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58073Form152.verified
end FusedCofactor58073

namespace FusedCofactor58081Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 970990790 (-29281) 50160 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 970990790 1300 31200 (-29281) 50160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29281) 50160 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29281) 50160 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58081Form120

namespace FusedCofactor58081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 970990790) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58081^2) : False := by
  apply PowerfulCofactorCharts.exclude 58081 970990790 242 [(-29281,50160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58081Form120.verified
end FusedCofactor58081

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table57857 : choices 7232 32 [57881,57977,58049,58057,58073,58081] #[47,5,3,0,13,3,5,29,3,53,11,3,7,149,3,0,5,3,31,7,3,5,131,3,0,0,3,0,0,3,13,5] := by unfold choices; decide +kernel
theorem exclude57857to58113 {b k x y : ℕ} (lo : 57857≤k) (hi : k<58113) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table57857 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor57881.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (57881^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤973226257^3*57881^2).trans z)) limit
  · apply FusedCofactor57977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (57977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤972151630^3*57977^2).trans z)) limit
  · apply FusedCofactor58049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤971347603^3*58049^2).trans z)) limit
  · apply FusedCofactor58057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤971258370^3*58057^2).trans z)) limit
  · apply FusedCofactor58073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤971079964^3*58073^2).trans z)) limit
  · apply FusedCofactor58081.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58081^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤970990791^3*58081^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor58129Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 970456187 (-57071) 11040 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 970456187 1300 31200 (-57071) 11040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57071) 11040 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57071) 11040 1300 31200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58129Form23

namespace FusedCofactor58129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 970456187) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58129^2) : False := by
  apply PowerfulCofactorCharts.exclude 58129 970456187 242 [(-57071,11040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58129Form23.verified
end FusedCofactor58129

namespace FusedCofactor58153Form168
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 970189161 (-1705) 58128 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 970189161 1298 31152 (-1705) 58128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1705) 58128 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1705) 58128 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58153Form168

namespace FusedCofactor58153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 970189161) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58153^2) : False := by
  apply PowerfulCofactorCharts.exclude 58153 970189161 242 [(-1705,58128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58153Form168.verified
end FusedCofactor58153

namespace FusedCofactor58169Form115
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 970011245 (-31719) 48760 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 970011245 1298 31152 (-31719) 48760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31719) 48760 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31719) 48760 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58169Form115

namespace FusedCofactor58169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 970011245) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58169^2) : False := by
  apply PowerfulCofactorCharts.exclude 58169 970011245 242 [(-31719,48760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58169Form115.verified
end FusedCofactor58169

namespace FusedCofactor58193Form92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 969744525 (-41265) 41032 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 969744525 1298 31152 (-41265) 41032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-41265) 41032 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-41265) 41032 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58193Form92

namespace FusedCofactor58193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 969744525) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58193^2) : False := by
  apply PowerfulCofactorCharts.exclude 58193 969744525 242 [(-41265,41032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58193Form92.verified
end FusedCofactor58193

namespace FusedCofactor58217Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 969477988 (-46665) 34808 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 969477988 1298 31152 (-46665) 34808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-46665) 34808 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0xa0050a0410820df4500d18540010020c0038c002026040020085830010408800200a282106513698409414001008404611014481945111141ca40000000e9003622000a781e84a15243600a84489f0304cc0024401000201802d6b01431a0946e0a24201426510820420842022001360000c14400002380240180021058a45589414310320420844100100104a0210000241500420401020434000808045109048053138126407308470a00c91a838503048000540e000314a204000402000000002536102800024080440b0240048180048060183c982000d3470a0324a4c027450190094a324828615a1c459b468022500272810088d598c001840000034141244426026000200102c442aa0d1c212032e00090e08ee0827704c82008aef4c40e8a8240240080a280000208a8545406a25e010630992b107202430322409581b6004c2300420210a020020002c2008080d06714321905201a41001100916800008008c0c801009020140d05331e86000402800b200d02808b3868c080ac8000814004280aa0c71b02708c600340001123355b420105a08330935a4091080204600088004403503961be22b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-46665) 34808 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58217Form76

namespace FusedCofactor58217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 969477988) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58217^2) : False := by
  apply PowerfulCofactorCharts.exclude 58217 969477988 242 [(-46665,34808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58217Form76.verified
end FusedCofactor58217

namespace FusedCofactor58297Form51
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 968590853 (-53095) 24072 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 968590853 1298 31152 (-53095) 24072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-53095) 24072 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-53095) 24072 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58297Form51

namespace FusedCofactor58297Form141
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 968590853 (-18535) 55272 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 968590853 1298 31152 (-18535) 55272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-18535) 55272 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-18535) 55272 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58297Form141

namespace FusedCofactor58297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 968590853) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58297^2) : False := by
  apply PowerfulCofactorCharts.exclude 58297 968590853 242 [(-53095,24072),(-18535,55272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58297Form51.verified
  · exact FusedCofactor58297Form141.verified
end FusedCofactor58297

namespace FusedCofactor58313Form67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 968413669 (-49335) 31088 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 968413669 1298 31152 (-49335) 31088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49335) 31088 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1046200a0202768e118c0210000c29100215645a08c091822207202190a771205a00c0400cc8005091a022c041524b0c02040cc1d822010021b0020218a40b0028985468042034080119000000ad54014d00016a4c0c08a01e0905a40126900000883000b031062195d0010081b00da403900024388a724810853238100c2302890904051040e11350908a1011011d4881a21062111610980d4209614041f486200228124264003406086c3e0000800e00190042100ac18694a20249c2810990a088185e8021845081af01229841023800029b51185044048204c204c05080a01602c04288910114000874044001045308b0c200014680045183402b4104cd18002810a01a200116869b466822000022220c62080840d020860a0601000845224841129006200296600b0c48d00404240060031680b0009000068e00d1404242406282808801683c412411904506522c51032008304039808000caa0a4c008008f23282c510024103d14001162858910103588060e0480509a08c094094404010d11380c008a3050108819500c08220c802940501006068c40122014600c48a2a48501801590021430804094000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49335) 31088 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58313Form67

namespace FusedCofactor58313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 968413669) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58313^2) : False := by
  apply PowerfulCofactorCharts.exclude 58313 968413669 242 [(-49335,31088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58313Form67.verified
end FusedCofactor58313

namespace FusedCofactor58321Form161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 968325108 (-6479) 57960 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 968325108 1298 31152 (-6479) 57960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6479) 57960 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6479) 57960 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58321Form161

namespace FusedCofactor58321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 968325108) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58321^2) : False := by
  apply PowerfulCofactorCharts.exclude 58321 968325108 242 [(-6479,57960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58321Form161.verified
end FusedCofactor58321

namespace FusedCofactor58337Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 968148046 (-57825) 7712 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 968148046 1298 31152 (-57825) 7712 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57825) 7712 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57825) 7712 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58337Form16

namespace FusedCofactor58337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 968148046) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58337^2) : False := by
  apply PowerfulCofactorCharts.exclude 58337 968148046 242 [(-57825,7712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58337Form16.verified
end FusedCofactor58337

namespace FusedCofactor58361Form56
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 967882604 (-52089) 26320 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 967882604 1298 31152 (-52089) 26320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52089) 26320 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-52089) 26320 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58361Form56

namespace FusedCofactor58361Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 967882604 (-7161) 57920 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 967882604 1298 31152 (-7161) 57920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7161) 57920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7161) 57920 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58361Form160

namespace FusedCofactor58361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 967882604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58361^2) : False := by
  apply PowerfulCofactorCharts.exclude 58361 967882604 242 [(-52089,26320),(-7161,57920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58361Form56.verified
  · exact FusedCofactor58361Form160.verified
end FusedCofactor58361

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table58113 : choices 7264 32 [58129,58153,58169,58193,58217,58297,58313,58321,58337,58361] #[3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,139,31,3,5,19,3,7,0,3,0,0,3,0,5,3,0] := by unfold choices; decide +kernel
theorem exclude58113to58369 {b k x y : ℕ} (lo : 58113≤k) (hi : k<58369) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table58113 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor58129.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58129^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤970456188^3*58129^2).trans z)) limit
  · apply FusedCofactor58153.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58153^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤970189162^3*58153^2).trans z)) limit
  · apply FusedCofactor58169.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58169^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤970011246^3*58169^2).trans z)) limit
  · apply FusedCofactor58193.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58193^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤969744526^3*58193^2).trans z)) limit
  · apply FusedCofactor58217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤969477989^3*58217^2).trans z)) limit
  · apply FusedCofactor58297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤968590854^3*58297^2).trans z)) limit
  · apply FusedCofactor58313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤968413670^3*58313^2).trans z)) limit
  · apply FusedCofactor58321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤968325109^3*58321^2).trans z)) limit
  · apply FusedCofactor58337.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58337^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤968148047^3*58337^2).trans z)) limit
  · apply FusedCofactor58361.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58361^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤967882605^3*58361^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor58369Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 967794164 (-42881) 39600 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 967794164 1298 31152 (-42881) 39600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-42881) 39600 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-42881) 39600 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58369Form88

namespace FusedCofactor58369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 967794164) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58369^2) : False := by
  apply PowerfulCofactorCharts.exclude 58369 967794164 242 [(-42881,39600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58369Form88.verified
end FusedCofactor58369

namespace FusedCofactor58393Form123
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 967528965 (-28135) 51168 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 967528965 1298 31152 (-28135) 51168 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28135) 51168 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x2d6018409004103b88240a80882a38908271048500800021419c301180102012018401864a928930638200a5a808614c2820400159039302410a6a34e018002a01080230b83b0b20218ccd901a35002905000d00da8005840443a2c20258d18698533100a52640d00048891203108480a2440089008d41822042444c000ea0102c286b1148c814000804417872800c2300200280aa20130204148050502068442a00166021288a44dc1901c45a830160aa100042c20702190200b2000132123290904064808410018960408081488484243800082130200c90f80078da81034b49320d8450001ada15a21a8640b462c5e21810609162b0103b0a8d1600a314000088000130d8435100024520890514363c4008e34656110bc5e00d440968c03c088b40453ac80a008520005c99401ce03a1205110d09cb0dc021071901d6071421981920341102500c008c428a00b0911401007209c1040c41ac50e0620000288199820a41a000420180e6603cd482102d0500b1204028020a302858a605592101d0402601860122ce7284045110ec089840848545d309a259e0049412102502005134c02e51c25f0000205800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28135) 51168 1298 31152 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58393Form123

namespace FusedCofactor58393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 967528965) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58393^2) : False := by
  apply PowerfulCofactorCharts.exclude 58393 967528965 242 [(-28135,51168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58393Form123.verified
end FusedCofactor58393

namespace FusedCofactor58417Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 967263948 (-55825) 17208 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 967263948 1296 31104 (-55825) 17208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-55825) 17208 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-55825) 17208 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58417Form36

namespace FusedCofactor58417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 967263948) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58417^2) : False := by
  apply PowerfulCofactorCharts.exclude 58417 967263948 242 [(-55825,17208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58417Form36.verified
end FusedCofactor58417

namespace FusedCofactor58441Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 966999112 (-56759) 13920 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 966999112 1296 31104 (-56759) 13920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-56759) 13920 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-56759) 13920 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58441Form29

namespace FusedCofactor58441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 966999112) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58441^2) : False := by
  apply PowerfulCofactorCharts.exclude 58441 966999112 242 [(-56759,13920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58441Form29.verified
end FusedCofactor58441

namespace FusedCofactor58481Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 966558121 (-57681) 9640 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 966558121 1296 31104 (-57681) 9640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57681) 9640 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57681) 9640 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58481Form20

namespace FusedCofactor58481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 966558121) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58481^2) : False := by
  apply PowerfulCofactorCharts.exclude 58481 966558121 242 [(-57681,9640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58481Form20.verified
end FusedCofactor58481

namespace FusedCofactor58537Form109
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 965941578 (-34775) 47088 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 965941578 1296 31104 (-34775) 47088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34775) 47088 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34775) 47088 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58537Form109

namespace FusedCofactor58537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 965941578) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58537^2) : False := by
  apply PowerfulCofactorCharts.exclude 58537 965941578 242 [(-34775,47088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58537Form109.verified
end FusedCofactor58537

namespace FusedCofactor58601Form101
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 965238159 (-38199) 44440 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 965238159 1296 31104 (-38199) 44440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38199) 44440 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38199) 44440 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58601Form101

namespace FusedCofactor58601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 965238159) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58601^2) : False := by
  apply PowerfulCofactorCharts.exclude 58601 965238159 243 [(-38199,44440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58601Form101.verified
end FusedCofactor58601

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table58369 : choices 7296 32 [58369,58393,58417,58441,58481,58537,58601] #[0,3,5,0,3,13,0,3,71,0,3,7,5,3,0,23,3,5,7,3,107,0,3,11,157,3,19,5,3,0,29,3] := by unfold choices; decide +kernel
theorem exclude58369to58625 {b k x y : ℕ} (lo : 58369≤k) (hi : k<58625) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table58369 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor58369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤967794165^3*58369^2).trans z)) limit
  · apply FusedCofactor58393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤967528966^3*58393^2).trans z)) limit
  · apply FusedCofactor58417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤967263949^3*58417^2).trans z)) limit
  · apply FusedCofactor58441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤966999113^3*58441^2).trans z)) limit
  · apply FusedCofactor58481.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58481^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤966558122^3*58481^2).trans z)) limit
  · apply FusedCofactor58537.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58537^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤965941579^3*58537^2).trans z)) limit
  · apply FusedCofactor58601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤965238160^3*58601^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor58633Form117
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 964886930 (-31255) 49608 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 964886930 1296 31104 (-31255) 49608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31255) 49608 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x408082554561480005a35023468800456020e308a022041c24200f0484c8105c064984481148328800c520c812dc04a00480b20a0a400ac4849014840c216504e802304e48900009c8117032050a0500c84200540812501bc07404b428a02c02a0204a3148511002100350a0141f40200a10c4641b3014481409030a6c115422000991a82002c8940445320685a8c2045000ac0a110c2c36420203cc0704060184040800c8e031b1810218184728060510029b0884381120840808e4588182c42928e4020a4202001203a51a5910033be002210048809180cd02c80406406430224082646701240041092c381146980019d08818000c0bc0e00366a8b11022086010870408100482cd41928041620159802510127020a2d0210486b0d4100141b22802180191605900409e8210262831c404c08c20166400209244824680585112208685004c3880159641019143440841a8020086844962069100108085a242262c7000971201a08627140a00054003d2c210c2152a90000042c23958d0801c084008d190380854014c30c010a90111c0cf122808052105a40868010d10c2240a260232058a0b0002c1c6022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31255) 49608 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58633Form117

namespace FusedCofactor58633Form132
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 964886930 (-23785) 53592 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 964886930 1296 31104 (-23785) 53592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23785) 53592 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23785) 53592 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58633Form132

namespace FusedCofactor58633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 964886930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58633^2) : False := by
  apply PowerfulCofactorCharts.exclude 58633 964886930 243 [(-31255,49608),(-23785,53592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58633Form117.verified
  · exact FusedCofactor58633Form132.verified
end FusedCofactor58633

namespace FusedCofactor58657Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 964623718 (-57505) 11568 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 964623718 1296 31104 (-57505) 11568 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57505) 11568 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57505) 11568 1296 31104 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58657Form24

namespace FusedCofactor58657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 964623718) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58657^2) : False := by
  apply PowerfulCofactorCharts.exclude 58657 964623718 243 [(-57505,11568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58657Form24.verified
end FusedCofactor58657

namespace FusedCofactor58753Form108
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 963572661 (-35425) 46872 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 963572661 1294 31056 (-35425) 46872 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-35425) 46872 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x82009021806b43150440540904778100a1208e410900062030e60a100126180218048040a940107183245258020414328610145942090327026a21080540018072c061013437074310a09400ac5809b3308680056c02c00018b1a404345c22409929402332865908c0489112000ac40244008914048003222420441828a235850d02015c9e8220100028130500100310c005381282040c80455000150885810282803b225114840669541a0305688e0269840e04342000831213200013401008210126020909444a0404081a4600c8410001c2421216c78007c24c010a21b04c92d2c081856116a16d60002081847a3462d0245437020351a24191000028c50068a0022b086c320001c6c28a09104a2474221a98b1c4008c03169022b007a3404d72880b4440e02993a0004a10002c2228121701ce8098e08403b0d39012606610a381ae23100300a4088280200a22434014523582302083904f6604500001181c180420005825041902104acf0199c0c01402048d00a0a26a8194685031420618064020b80802228808539cd12ba2a1210219103720a4801e6916432032c8a0040a40828100003e90e29d800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x38011d088240101425493204257062c4fa8192210604289ce0420004000c0219022622030611b08dc860020208640881452492488224381c910a2a01c10a249861e00a040b008450021820191100c018811001463425e21800d315020148b13954b012400210205465edd44480028022a02c14020001c30455002800518011102000032442010138108b000421f522027200171041910100844890210601228044b0007203ff08422d20026000010698208028800242040080608400504d082410a04510428200020411440401a0c010007a4c000c0012013eeb810082e4041015810e32c12096450301a042009002181813120092628c52924e15240206a61115510224141aac10523e308074100012880c016168465696180400a0309290000050118008040000f0984261001409d000022224308496e21c2398000c002244288000c9802c4018020802451000262a38ae20a02326bd114a8142a010909640439822260a9314880c2303c42b188b53862914050b1080c40e0701e4403035c8021210185a00042801692e448050c2c86a14c001022460080001262188084cea33ba01f00a0c6484c812616a42224682405602486b041ac12491c2010138104080a60026000c080025a04822058496020000049e280c068f0604a0140202a28d25c0601f8a008004290005416018e86040c80000080c18d02044f54301c0504010850421540494b043b32481300105092209300a000212100020d40808022a888290802788538c80000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x1ae1108a03808312003e454210380c244000130e648407901000305543813180c0100055108b20084e46204110ba580549410401280008040308411286a8811391005c0010509c90142900026c94ac4012b084a47040800c09102c00130213d00810845c419400093304100080c132c210038840800c082300a272060300310023032d42842010105c1098020b9704110335154001820030a29308c6328080000c2c320033140003c810c452040106c10358068803120a20c0880830086f8800021058022b000c00304b50020401031d292814910809348095101069090080200c00052a1250c514100830d403c3211004022025a82400e050020168163038829048502822d8902200c0725c02c00a08043800820a100030033f08b8091c048082c4000c04898010100a507110116202a2200c91009080f02c624412500405004d20600114a88d10102d08c50050402a82508048067a00842508001805a3811840298a018044608108141701022164068002521042410145861414044e08005000240945de04009941400688901580606844d2288805002005c0810c04040812700922001882581d1244000920650190138645041851a608061910124860c81823820009008822600825880280894750a022200009410091003a802c20580d12085c2108020b008c020120804042a0419c40024000ca46c998a828006a0211660811c2220800850e04888130091020640042c514ac928964082221040040431500806f0000064489084c280384004080402c6ab802022a5014820c2a10000c8805269095000106800482288986002842804820249c00a8180810080daa4186090048020203c248084442484200001164729716b1d977e)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-35425) 46872 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58753Form108

namespace FusedCofactor58753Form153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 963572661 (-11935) 57528 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 963572661 1294 31056 (-11935) 57528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11935) 57528 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x52040218508013100301424a8a24680c5008900462c0c0101405280260882060153022101018a2006039116180404520520620a2140240e0c0235a101123428d1000117810480114682989e20020064a0ba6000203380418000981146894c14413104904782d00a202828c048484051600e2c00012001a02d1800c00480040162461a00cda8008c0129104248944200100c0a0c208160420208c6088880000882cc532c2d10008b00a10280031664105aa0583144002c50000861a2194410004405c200051011222840680d00a021406408640824040143115b28000388104328901eb0214430802f430220a1321028724808a52c306a01084013800e0020000f86c20c058004c8490088008c25f04050d2085603210d1108c108b022571011010a21215910e0611404121228188201038994210249ca238480013804b601b020100175328c1181a001822000012c9004b4120700a206064ad00116500556a0000013100205808402c14322801a04a3088801b08010088360660408061a4952406880b1214002260040600b4091dca130809c08883120620b44d50801328600010806310a2dc8080a008c41800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11935) 57528 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58753Form153

namespace FusedCofactor58753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 963572661) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58753^2) : False := by
  apply PowerfulCofactorCharts.exclude 58753 963572661 243 [(-35425,46872),(-11935,57528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58753Form108.verified
  · exact FusedCofactor58753Form153.verified
end FusedCofactor58753

namespace FusedCofactor58769Form112
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 963397763 (-33681) 48160 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 963397763 1294 31056 (-33681) 48160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33681) 48160 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33681) 48160 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58769Form112

namespace FusedCofactor58769Form137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 963397763 (-21231) 54800 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 963397763 1294 31056 (-21231) 54800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21231) 54800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21231) 54800 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58769Form137

namespace FusedCofactor58769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 963397763) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58769^2) : False := by
  apply PowerfulCofactorCharts.exclude 58769 963397763 243 [(-33681,48160),(-21231,54800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58769Form112.verified
  · exact FusedCofactor58769Form137.verified
end FusedCofactor58769

namespace FusedCofactor58873Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 962262858 (-53465) 24648 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 962262858 1294 31056 (-53465) 24648 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-53465) 24648 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-53465) 24648 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58873Form52

namespace FusedCofactor58873Form83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 962262858 (-45095) 37848 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 962262858 1294 31056 (-45095) 37848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-45095) 37848 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-45095) 37848 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58873Form83

namespace FusedCofactor58873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 962262858) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58873^2) : False := by
  apply PowerfulCofactorCharts.exclude 58873 962262858 243 [(-53465,24648),(-45095,37848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor58873Form52.verified
  · exact FusedCofactor58873Form83.verified
end FusedCofactor58873

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table58625 : choices 7328 32 [58633,58657,58753,58769,58873] #[5,0,3,223,0,3,23,7,3,79,5,3,13,11,3,5,0,3,0,53,3,7,127,3,11,5,3,29,7,3,5,0] := by unfold choices; decide +kernel
theorem exclude58625to58881 {b k x y : ℕ} (lo : 58625≤k) (hi : k<58881) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table58625 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor58633.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58633^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤964886931^3*58633^2).trans z)) limit
  · apply FusedCofactor58657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤964623719^3*58657^2).trans z)) limit
  · apply FusedCofactor58753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤963572662^3*58753^2).trans z)) limit
  · apply FusedCofactor58769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤963397764^3*58769^2).trans z)) limit
  · apply FusedCofactor58873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤962262859^3*58873^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor58889Form125
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 962088554 (-27639) 52000 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 962088554 1294 31056 (-27639) 52000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27639) 52000 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27639) 52000 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58889Form125

namespace FusedCofactor58889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 962088554) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58889^2) : False := by
  apply PowerfulCofactorCharts.exclude 58889 962088554 243 [(-27639,52000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58889Form125.verified
end FusedCofactor58889

namespace FusedCofactor58897Form136
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 962001431 (-21905) 54672 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 962001431 1294 31056 (-21905) 54672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21905) 54672 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x13a4210591409001040806a18c20144118092a8d408084045a053185041060a01301b14a000091026144000f2a104340108213c0404a10044010ecd05508051853002022110907088100b888182e800000f84050420854840124844004504980102883102504503400c5c88220890524a0dc082440100022c6c8441624100040242018b341a0c00202c0076a3820021740c40988ca2a001402cd010003a0c294a88112682890a0000900008404000f22b816581e60420200b4043240c4804070351402461841900381052882f22004359094080811c0888018880842580162060462090020082c1006a2023000b092043243000481028d005800c01201922210855ca596300c401014000500040405ce8a0910400224118904210180c06a0065028004c52009400004293310a13610405810818604228b8064100212004845415188010002b96018018064420110a0388289237ac0010106022001719380403084054108826428f0010b422000d102081002453210a0382600209601a61401010480072380989814840a2406450070000c0290a1088c002810602c85000120c0126561a20253840102420245d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21905) 54672 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58897Form136

namespace FusedCofactor58897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 962001431) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58897^2) : False := by
  apply PowerfulCofactorCharts.exclude 58897 962001431 243 [(-21905,54672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58897Form136.verified
end FusedCofactor58897

namespace FusedCofactor58913Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 961827246 (-49665) 31688 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 961827246 1294 31056 (-49665) 31688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49665) 31688 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49665) 31688 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58913Form68

namespace FusedCofactor58913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 961827246) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58913^2) : False := by
  apply PowerfulCofactorCharts.exclude 58913 961827246 243 [(-49665,31688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58913Form68.verified
end FusedCofactor58913

namespace FusedCofactor58921Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 961740182 (-30121) 50640 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 961740182 1294 31056 (-30121) 50640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30121) 50640 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x124409600280404e6080230520207c182c05004001439102900d0c830022d010200444080ecc04e800232c9400180a00f20106813041508622ba00021a0041826248042c40462109544820240271144060e003520808323102408420c5a0e242129034c6890080242410800210b20b0805400400b81c741c1080210808a422d008045424ca0083508090b500107101c0006221220040133688420841100123961020488868209166242088b58206400504408848100952019424180103016188a02a011b88004034c08621300000ca8800c2980304816043c6540508801581411c00124c186c390c0005840441c02481a8408b208766012208090300420691968008140210240954100ebd04a0012422061c003982441601440d212223094600020258130ca140d001082084f0840e11282a510010b80040119a898094a0500260c018eb214008a442005082d48201081311048800224d698281c00826800204d10528a8040810203167480106828e806011c00012c40838184164860010ac440a9122014400705010a0182f10a2803ea4008040872405a81c10c900288825106001098415888284ae019002000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30121) 50640 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58921Form120

namespace FusedCofactor58921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 961740182) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58921^2) : False := by
  apply PowerfulCofactorCharts.exclude 58921 961740182 243 [(-30121,50640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58921Form120.verified
end FusedCofactor58921

namespace FusedCofactor58937Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 961566114 (-5145) 58712 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 961566114 1294 31056 (-5145) 58712 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-5145) 58712 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-5145) 58712 1294 31056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor58937Form164

namespace FusedCofactor58937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 961566114) (cop : x.Coprime y) (eq : x^4+y^4=b^3*58937^2) : False := by
  apply PowerfulCofactorCharts.exclude 58937 961566114 243 [(-5145,58712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor58937Form164.verified
end FusedCofactor58937

namespace FusedCofactor59009Form103
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 960783784 (-37791) 45320 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 960783784 1292 31008 (-37791) 45320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37791) 45320 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-37791) 45320 1292 31008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59009Form103

namespace FusedCofactor59009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 960783784) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59009^2) : False := by
  apply PowerfulCofactorCharts.exclude 59009 960783784 243 [(-37791,45320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59009Form103.verified
end FusedCofactor59009

namespace FusedCofactor59057Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 960263113 (-55185) 21032 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 960263113 1292 31008 (-55185) 21032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-55185) 21032 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-55185) 21032 1292 31008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59057Form44

namespace FusedCofactor59057Form124
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 960263113 (-28305) 51832 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 960263113 1292 31008 (-28305) 51832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28305) 51832 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28305) 51832 1292 31008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59057Form124

namespace FusedCofactor59057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 960263113) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59057^2) : False := by
  apply PowerfulCofactorCharts.exclude 59057 960263113 244 [(-55185,21032),(-28305,51832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor59057Form44.verified
  · exact FusedCofactor59057Form124.verified
end FusedCofactor59057

namespace FusedCofactor59113Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 959656555 (-58985) 3888 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 959656555 1292 31008 (-58985) 3888 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-58985) 3888 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-58985) 3888 1292 31008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59113Form8

namespace FusedCofactor59113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 959656555) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59113^2) : False := by
  apply PowerfulCofactorCharts.exclude 59113 959656555 244 [(-58985,3888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59113Form8.verified
end FusedCofactor59113

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table58881 : choices 7360 32 [58889,58897,58913,58921,58937,59009,59057,59113] #[3,0,0,3,0,0,3,0,5,3,7,109,3,5,11,3,0,7,3,13,23,3,0,5,3,11,37,3,5,0,3,7] := by unfold choices; decide +kernel
theorem exclude58881to59137 {b k x y : ℕ} (lo : 58881≤k) (hi : k<59137) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table58881 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor58889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤962088555^3*58889^2).trans z)) limit
  · apply FusedCofactor58897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤962001432^3*58897^2).trans z)) limit
  · apply FusedCofactor58913.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58913^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤961827247^3*58913^2).trans z)) limit
  · apply FusedCofactor58921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤961740183^3*58921^2).trans z)) limit
  · apply FusedCofactor58937.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (58937^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤961566115^3*58937^2).trans z)) limit
  · apply FusedCofactor59009.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59009^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤960783785^3*59009^2).trans z)) limit
  · apply FusedCofactor59057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤960263114^3*59057^2).trans z)) limit
  · apply FusedCofactor59113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤959656556^3*59113^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor59209Form85
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 958618965 (-44759) 38760 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 958618965 1292 31008 (-44759) 38760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-44759) 38760 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x14080001f48714ec065914008148101052400f348b21974542420432206e111440429ce68940c300c8041701013540ca342818a1802804091a014148108256780cce070084000b04a08333022800008c0e046b04604107209e010051121a00a284620060148110500930330851c0d70131c1080761a72161114090b80e74053274000942002026b94405a22078062d2045600f47a110d4c58e200478d851412209448801158436190000220000518a00d142a1b8101a8d120c10308f468c5a04c2b08b50b6b0001443609925a58102b63c003e1260085908200038484242250202040d23001042024c04121298909900009a00813081c0868400102a0d0182b44701307644a229080cd200a8442c081414025040819008aa028008018860029c3d0440200050260511ac2868100ae40064448408830562012200448a02421180912224001404c94a01199432c3163480868b8448434002b601600041280158b01366630809a1b83a18842100a800300e582ca1048193813510040828650c20294a00838c192292e4c300430090081003101873050800020142411c821218a82202a04823bc10401204300d68000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-44759) 38760 1292 31008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59209Form85

namespace FusedCofactor59209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 958618965) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59209^2) : False := by
  apply PowerfulCofactorCharts.exclude 59209 958618965 244 [(-44759,38760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59209Form85.verified
end FusedCofactor59209

namespace FusedCofactor59233Form128
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 958360006 (-26465) 52992 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 958360006 1290 30960 (-26465) 52992 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26465) 52992 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26465) 52992 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59233Form128

namespace FusedCofactor59233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 958360006) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59233^2) : False := by
  apply PowerfulCofactorCharts.exclude 59233 958360006 244 [(-26465,52992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59233Form128.verified
end FusedCofactor59233

namespace FusedCofactor59273Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 957928795 (-43785) 39952 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 957928795 1290 30960 (-43785) 39952 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-43785) 39952 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x2d6018409004103b88240a80882a38908271048500800021419c301180102012018401864a928930638200a5a808614c2820400159039302410a6a34e018002a01080230b83b0b20218ccd901a35002905000d00da8005840443a2c20258d18698533100a52640d00048891203108480a2440089008d41822042444c000ea0102c286b1148c814000804417872800c2300200280aa20130204148050502068442a00166021288a44dc1901c45a830160aa100042c20702190200b2000132123290904064808410018960408081488484243800082130200c90f80078da81034b49320d8450001ada15a21a8640b462c5e21810609162b0103b0a8d1600a314000088000130d8435100024520890514363c4008e34656110bc5e00d440968c03c088b40453ac80a008520005c99401ce03a1205110d09cb0dc021071901d6071421981920341102500c008c428a00b0911401007209c1040c41ac50e0620000288199820a41a000420180e6603cd482102d0500b1204028020a302858a605592101d0402601860122ce7284045110ec089840848545d309a259e0049412102502005134c02e51c25f0000205800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-43785) 39952 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59273Form88

namespace FusedCofactor59273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 957928795) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59273^2) : False := by
  apply PowerfulCofactorCharts.exclude 59273 957928795 244 [(-43785,39952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59273Form88.verified
end FusedCofactor59273

namespace FusedCofactor59281Form41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 957842611 (-55919) 19680 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 957842611 1290 30960 (-55919) 19680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-55919) 19680 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-55919) 19680 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59281Form41

namespace FusedCofactor59281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 957842611) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59281^2) : False := by
  apply PowerfulCofactorCharts.exclude 59281 957842611 244 [(-55919,19680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59281Form41.verified
end FusedCofactor59281

namespace FusedCofactor59321Form64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 957411982 (-51129) 30080 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 957411982 1290 30960 (-51129) 30080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-51129) 30080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-51129) 30080 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59321Form64

namespace FusedCofactor59321Form139
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 957411982 (-20679) 55600 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 957411982 1290 30960 (-20679) 55600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20679) 55600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x128444880a84b1d822088982018380a20a1118382444200c0209203e1500414003a071320334130058890a4b80d00d04314002059147308004b2306480a0a8189100111ac150a00256c4711380432680104000e492100e5584121ca804290c78250204405a2c89012400446d070401ae227004028208a0401615b0c00048894090e29111a12005c3014094830c4e042201204409730800261006a66a824410c0040242031248c0e903024855a835030425100029028e62400d26185004082315840c854470000a11500004c819612002a10638a0302000182381171e29082c809b2400750a0c212b9821882469520c9021005e2200060123dca8e325e8000201820524060192814410005418b0978121410ce264016000f9b221c450109803c080ad06030a29200642084b050899d68202a0f10800949789301051081b2069008dd10402914000334280742900129100864980209c12091c1e21004027a8824a0280828312a1008a9006c41515424302a600abc000860905b00209886281863024c00e844a02220c0700e007254ac04a0404805b59315020a210614d23892108cc10080a42552951010007800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20679) 55600 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59321Form139

namespace FusedCofactor59321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 957411982) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59321^2) : False := by
  apply PowerfulCofactorCharts.exclude 59321 957411982 244 [(-51129,30080),(-20679,55600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor59321Form64.verified
  · exact FusedCofactor59321Form139.verified
end FusedCofactor59321

namespace FusedCofactor59369Form155
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 956895866 (-11319) 58280 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 956895866 1290 30960 (-11319) 58280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11319) 58280 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11319) 58280 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59369Form155

namespace FusedCofactor59369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 956895866) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59369^2) : False := by
  apply PowerfulCofactorCharts.exclude 59369 956895866 244 [(-11319,58280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59369Form155.verified
end FusedCofactor59369

namespace FusedCofactor59377Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 956809914 (-56785) 17352 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 956809914 1290 30960 (-56785) 17352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-56785) 17352 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-56785) 17352 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59377Form36

namespace FusedCofactor59377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 956809914) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59377^2) : False := by
  apply PowerfulCofactorCharts.exclude 59377 956809914 244 [(-56785,17352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59377Form36.verified
end FusedCofactor59377

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table59137 : choices 7392 32 [59209,59233,59273,59281,59321,59369,59377] #[13,3,149,67,3,59,5,3,53,0,3,5,0,3,179,11,3,0,0,3,7,5,3,0,79,3,5,7,3,0,0,3] := by unfold choices; decide +kernel
theorem exclude59137to59393 {b k x y : ℕ} (lo : 59137≤k) (hi : k<59393) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table59137 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor59209.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59209^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤958618966^3*59209^2).trans z)) limit
  · apply FusedCofactor59233.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59233^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤958360007^3*59233^2).trans z)) limit
  · apply FusedCofactor59273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤957928796^3*59273^2).trans z)) limit
  · apply FusedCofactor59281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤957842612^3*59281^2).trans z)) limit
  · apply FusedCofactor59321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤957411983^3*59321^2).trans z)) limit
  · apply FusedCofactor59369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤956895867^3*59369^2).trans z)) limit
  · apply FusedCofactor59377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤956809915^3*59377^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor59393Form127
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 956638069 (-27135) 52832 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 956638069 1290 30960 (-27135) 52832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27135) 52832 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27135) 52832 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59393Form127

namespace FusedCofactor59393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 956638069) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59393^2) : False := by
  apply PowerfulCofactorCharts.exclude 59393 956638069 244 [(-27135,52832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59393Form127.verified
end FusedCofactor59393

namespace FusedCofactor59417Form61
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 956380445 (-51975) 28792 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 956380445 1290 30960 (-51975) 28792 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-51975) 28792 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-51975) 28792 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59417Form61

namespace FusedCofactor59417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 956380445) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59417^2) : False := by
  apply PowerfulCofactorCharts.exclude 59417 956380445 244 [(-51975,28792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59417Form61.verified
end FusedCofactor59417

namespace FusedCofactor59441Form145
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 956122994 (-17391) 56840 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 956122994 1290 30960 (-17391) 56840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-17391) 56840 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-17391) 56840 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59441Form145

namespace FusedCofactor59441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 956122994) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59441^2) : False := by
  apply PowerfulCofactorCharts.exclude 59441 956122994 244 [(-17391,56840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59441Form145.verified
end FusedCofactor59441

namespace FusedCofactor59473Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 955779996 (-49105) 33552 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 955779996 1290 30960 (-49105) 33552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49105) 33552 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49105) 33552 1290 30960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59473Form72

namespace FusedCofactor59473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 955779996) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59473^2) : False := by
  apply PowerfulCofactorCharts.exclude 59473 955779996 244 [(-49105,33552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59473Form72.verified
end FusedCofactor59473

namespace FusedCofactor59497Form84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 955522949 (-45385) 38472 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 955522949 1288 30912 (-45385) 38472 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-45385) 38472 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-45385) 38472 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59497Form84

namespace FusedCofactor59497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 955522949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59497^2) : False := by
  apply PowerfulCofactorCharts.exclude 59497 955522949 244 [(-45385,38472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59497Form84.verified
end FusedCofactor59497

namespace FusedCofactor59513Form172
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 955351681 (-345) 59512 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 955351681 1288 30912 (-345) 59512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-345) 59512 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-345) 59512 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59513Form172

namespace FusedCofactor59513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 955351681) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59513^2) : False := by
  apply PowerfulCofactorCharts.exclude 59513 955351681 244 [(-345,59512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59513Form172.verified
end FusedCofactor59513

namespace FusedCofactor59561Form5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 954838336 (-59511) 2440 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 954838336 1288 30912 (-59511) 2440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-59511) 2440 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-59511) 2440 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59561Form5

namespace FusedCofactor59561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 954838336) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59561^2) : False := by
  apply PowerfulCofactorCharts.exclude 59561 954838336 245 [(-59511,2440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59561Form5.verified
end FusedCofactor59561

namespace FusedCofactor59617Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 954240303 (-59455) 4392 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 954240303 1288 30912 (-59455) 4392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-59455) 4392 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x4808481004394808b0d4c900609000142680c10280062210a128060001c0144c048a0425032320389c00241010050cb00d20800c8380a1099448010208116000885a1001e284c8221054042180403931d000880c1010006bd892282380a1100844c0300300d3a8001002315054424009080104c03a28840c30210340410d90a1199284000052009464002814c00ac060301084123104880041120a2e74040400140005010046018d34a75421088930090060034016281024001849840921a0018808ac01068200801208c40c08d00348420223002220710202052135840089e8229410380130430c48051581c0402460498405a0080840cf034d03a89e0004042000120000a12282c91022a52860b80010166805000a8a623204605d0800838adc0068080060b059a30084804001048d04426c6880010044820760a4941220882274600581441481182281003241440044249004254208414043e000002e830223a010221c121108808019431402154166e10044010a40407908210058410a9e000450c81120000a51b01900a0c1041431940b44042020562a92031045008630ac020410012051341084b9022b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x9545044c8828aa549a833d0bcc159202a18c1ce0c615070c12425a424830e0c9a03a170164c195268730ce164a949d501cb4e02ae48070bd33ccbd0e018012a68c595200777414ca053282ee103d5c2790eaf0229110ac2435088963824168c5a0907116908139c8109688016770303b9a0056d0090660900b6b8d35d4000aeb2c6297173108ce8e9400382d703ad07004a3013542ac80c52426a1e739e159084133c089103cc82962e4137b209d1a2691605bda068964e340c08c40c0b1d7e055850a1aa07e539442048108a72f4306137ec860c2d8c44d952a6c88c64e9c590609a3972274e2c8304d1cb931889b2a54d9118da18309bf6430616a728840902114e5bf02ac2850d503f1c6818118818163b348b02ded0344b22c5c826f6413a342099e044881e641484d43ce73c2b21051809aa1564062900705ae075a0e0094b8b988467474a31a6ba80015d658cb680483304805b5002cee0607734008b48409ce4084b4470482d18b4120e3488856121a8444b207ab84f21d5e043ba0a6502994177300254d18b2a400e0385e99e65e870093aa03969c055c94a934398670b254819340742e02c9838609212d212418705431839c18c2a0a4d419e85e60ac912a8a0899105154b713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-59455) 4392 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59617Form9

namespace FusedCofactor59617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 954240303) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59617^2) : False := by
  apply PowerfulCofactorCharts.exclude 59617 954240303 245 [(-59455,4392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59617Form9.verified
end FusedCofactor59617

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table59393 : choices 7424 32 [59393,59417,59441,59473,59497,59513,59561,59617] #[0,191,3,0,5,3,0,13,3,5,0,3,19,0,3,0,7,3,29,5,3,0,71,3,5,23,3,11,0,3,7,19] := by unfold choices; decide +kernel
theorem exclude59393to59649 {b k x y : ℕ} (lo : 59393≤k) (hi : k<59649) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table59393 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor59393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤956638070^3*59393^2).trans z)) limit
  · apply FusedCofactor59417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤956380446^3*59417^2).trans z)) limit
  · apply FusedCofactor59441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤956122995^3*59441^2).trans z)) limit
  · apply FusedCofactor59473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤955779997^3*59473^2).trans z)) limit
  · apply FusedCofactor59497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤955522950^3*59497^2).trans z)) limit
  · apply FusedCofactor59513.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59513^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤955351682^3*59513^2).trans z)) limit
  · apply FusedCofactor59561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤954838337^3*59561^2).trans z)) limit
  · apply FusedCofactor59617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤954240304^3*59617^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor59729Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 953047043 (-39729) 44600 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 953047043 1288 30912 (-39729) 44600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-39729) 44600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-39729) 44600 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59729Form100

namespace FusedCofactor59729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 953047043) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59729^2) : False := by
  apply PowerfulCofactorCharts.exclude 59729 953047043 245 [(-39729,44600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59729Form100.verified
end FusedCofactor59729

namespace FusedCofactor59753Form77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 952791830 (-47895) 35728 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 952791830 1288 30912 (-47895) 35728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-47895) 35728 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-47895) 35728 1288 30912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59753Form77

namespace FusedCofactor59753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 952791830) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59753^2) : False := by
  apply PowerfulCofactorCharts.exclude 59753 952791830 245 [(-47895,35728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59753Form77.verified
end FusedCofactor59753

namespace FusedCofactor59809Form47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 952196996 (-55391) 22560 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 952196996 1286 30864 (-55391) 22560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-55391) 22560 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-55391) 22560 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59809Form47

namespace FusedCofactor59809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 952196996) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59809^2) : False := by
  apply PowerfulCofactorCharts.exclude 59809 952196996 245 [(-55391,22560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59809Form47.verified
end FusedCofactor59809

namespace FusedCofactor59833Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951942351 (-58265) 13608 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 951942351 1286 30864 (-58265) 13608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-58265) 13608 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x1728e12f8000102c204a0400a26980184d12cf0024a09d8113081090a8ba916739420228884203a0804c030c00518142c5302ac9a0a016240805004073301e6a410817041483400084030703100001440cce4138208188358b450058488a0080282204a018011886b038a10cc0c9013961b80420e3202e701d0902888684010a4000b9328060445a0229d64058bc01a8812d1806200471a32b0885c48a41120a286c78000986c21a8800a2c014628000111048b158081d85448168c58bc430208000d6d0ad10d4302069692641b08a1006487c003c6d49084870001042600c4b0204040a445212080c9010820100590000990918200085840e0432480e22d4180b0552cc042511489b82282810342215000154402604082903940061180100141902800100882f07500816143588a683044084889800240512200448046a000911224062114c2998805293204887458404b1a308006806d4002c2099b20346a00520a1185c1d859010c469c030005402100ac81c9812085355010c298504080149449831c10052e040240308030c90010a0ce1808c0012104e2090a0101dc412054044151c5ac03081200820000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x4101420288181248006492b0020002880054801014420002218580030c212c00804041200a80c06220104120482908c0810c0080412589508008008008a284700100022020404088c02098400152004828600282424082d080280009000058030604c080380480a1240150282c00008a0a03080022880020c1969210404000084201426000214888814348000502a100040850442030a100086018022007c004480400162e000106444790000880003008441a0020144101028987008100f000105008c020202922080282220418e0411408024001000910508380900028400c44c801400140099118010a000480e085044800400120081441038c102220a008224a020201880504000780408070c8a040411402002c1108060000880004f1113040003a340010091001f002200c030800428602110508100042a050000961408889420003214021080001010424b4c1820008a2000860282880001a0a0540124280900e00819030600d000048000a0085a0812120a0030a09002540010c820188810102022000400710a288008008008548d2410080184081884a0902410402230180a802410100801a42186000d0c2200021140400950008a0002006a4930009240c08a021404100000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x88068408c208d044080114e5c12224320120503068aa92218408a6d2001c02000648309c028c106c280880000c64088245ac824e2010006087f04c600a1840ae802c00403048418aa081256010808b10200c4186040842b0a086d0ce0c2005249c06240917213831004288a0019e280120480002a9304c500a040504212980884c5080101221040000464cc0522c84285040998a844c08188420809d08a016a12ed8002071008001068004003090fa4408c805410161102991020241e240030100700210068a2428a18aa8024d0290000426201a94400180848008514746b004c509a01082223267081040048908427a08405e081028272400592029203108cc0b0a4841009184253ec4040980822000292830a41e1004761942428001c3004240005846380064090486042c124080310361003410d281c402008c090f9498800044055870014181720002840182b014885c18843510111ca08628a2c040420c112080a4016a0d6442a1360e0001a6806c0328e009008d02a006da4d02220080d6406028401080071371142046590800b0418241081488890a04621280300234e84c0078844008ad89412900a981316098040c12aaa40d41a400410440070a88102c408d8b602080080840618080015005313820a4088178e01600690907540184a81426082004114584406a011e01081b40002100d30a148093088c980881083440928050043987c130908082402ac25090051a00a8002021026d0800c0680e8a84c0104813ad0000000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0xa608890260418c065a441c00e068410a0cb0e880dc02421223068e301801d022007c2288080e0077e0049188885640c20253d00a24304004e1200d000108560700014aa80353212224a2066200162c1aea0040087480a035308041948400210308424893bc900072060802003022474481000405003880001054812402100a4e24da42c80833362015028882831000d48003088854800306040410ce062814b04e00030ca845c2720edc640022100288c292d0008440004001e08040021081439060184000a8004440150c4404104ac3054f5061010090d69108ca9180828c082005800404181500843e02e0d42084801180088d604082081309451890290e0900882ca308026c3054240101120025022089a007252534062003918020700022440081215020207118c82000050012d02092004429000d2a140a1220108922ce8a11151880e0841222305c08a8020f8250400c4200248290301054d150163020280624808804120096201109045108000040ba10210334b1a2040a2c88008812a0800e0100e003012e0950a0120b8c18080000ccc028081800e0000208000a872a08982b88904e5085000871c848b02608e02120286320d1b4412100010414ac1140300104405008400c00a011c1849006004c040a103b0028c812057408240210498408280204448a010940200240605014cd036a11650202010720c13a1121c04120c012039708000003024a2c52c40d8842080000e004001262584108810203012420a20410282610004920002a0a17041106b185b0008119200108417000100c0015200082048c9065002407402409000824020400150109c04404104200b023821000010c5902248041047ee9b8d68e94e26880),
      (73,35,5,3,0x1eb22c742790b8d135f,0x60300890698488001025a0096020101040850c4a800099402404280104d1008018452009800c005010a4620140909c041318000802305100242d71200009000400e00c1cc2400030a02034044270a2a0800022081e020004c8006081812200880411a00c40105420040243c0588020a20852084040125240000104219445404a0200022445100808d402081500001680761440a04040846120340181220366002404010558c04018008044c04a010108382055000b0028309280601804000830005800c1a30000381e1225040000003501d000024806ec0108a025c700026124080000a200210811090010864988a801089b040410050304a088080888400c38016a000051000a0239088180002001212c8a0520004410c014284400018a30004eca008804005e2040100898810c0a118204028c00108220d000a18081407110024901080145850888850d140084049200447014080c280058220040018a01020c42818408c880401023d0010288029b9000628c000010a14018411000250289a4240020000c0884e2028004500002b400e180108880808829061500410106c88400a88493084004844084200628000081243200071d20288401bb009200005c056000000105224340e000062c1800d00060800100c0300a4860a00680055020e08404129019100800c01018d504010120033602240801602431081010281343700b4000054082005880804511220002029015114c210400001252401010825082282028d01e12010021504001802c41008802240c08300099000203c0822400082a2872110160202860001219c1803800000480002475a12004d062008000c64101c80814023128405001802c802510c00804590400a1012014c8000a9185081040402034802d204000890cb04880603014dd38bd86f472eca0)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-58265) 13608 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59833Form28

namespace FusedCofactor59833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 951942351) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59833^2) : False := by
  apply PowerfulCofactorCharts.exclude 59833 951942351 245 [(-58265,13608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor59833Form28.verified
end FusedCofactor59833

namespace FusedCofactor59849Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951772682 (-50601) 31960 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 951772682 1286 30864 (-50601) 31960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-50601) 31960 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-50601) 31960 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59849Form68

namespace FusedCofactor59849Form107
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951772682 (-36951) 47080 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 951772682 1286 30864 (-36951) 47080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-36951) 47080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-36951) 47080 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59849Form107

namespace FusedCofactor59849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 951772682) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59849^2) : False := by
  apply PowerfulCofactorCharts.exclude 59849 951772682 245 [(-50601,31960),(-36951,47080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor59849Form68.verified
  · exact FusedCofactor59849Form107.verified
end FusedCofactor59849

namespace FusedCofactor59881Form115
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951433571 (-33431) 49680 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 951433571 1286 30864 (-33431) 49680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33431) 49680 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33431) 49680 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59881Form115

namespace FusedCofactor59881Form141
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951433571 (-20119) 56400 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 951433571 1286 30864 (-20119) 56400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20119) 56400 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20119) 56400 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59881Form141

namespace FusedCofactor59881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 951433571) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59881^2) : False := by
  apply PowerfulCofactorCharts.exclude 59881 951433571 245 [(-33431,49680),(-20119,56400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor59881Form115.verified
  · exact FusedCofactor59881Form141.verified
end FusedCofactor59881

namespace FusedCofactor59897Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951264129 (-59175) 9272 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 951264129 1286 30864 (-59175) 9272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-59175) 9272 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-59175) 9272 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59897Form19

namespace FusedCofactor59897Form124
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 951264129 (-29145) 52328 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 951264129 1286 30864 (-29145) 52328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29145) 52328 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29145) 52328 1286 30864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor59897Form124

namespace FusedCofactor59897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 951264129) (cop : x.Coprime y) (eq : x^4+y^4=b^3*59897^2) : False := by
  apply PowerfulCofactorCharts.exclude 59897 951264129 245 [(-59175,9272),(-29145,52328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor59897Form19.verified
  · exact FusedCofactor59897Form124.verified
end FusedCofactor59897

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table59649 : choices 7456 32 [59729,59753,59809,59833,59849,59881,59897] #[3,13,5,3,37,7,3,5,211,3,0,31,3,0,13,3,23,5,3,7,0,3,5,0,3,0,7,3,11,0,3,0] := by unfold choices; decide +kernel
theorem exclude59649to59905 {b k x y : ℕ} (lo : 59649≤k) (hi : k<59905) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table59649 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor59729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤953047044^3*59729^2).trans z)) limit
  · apply FusedCofactor59753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤952791831^3*59753^2).trans z)) limit
  · apply FusedCofactor59809.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59809^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤952196997^3*59809^2).trans z)) limit
  · apply FusedCofactor59833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤951942352^3*59833^2).trans z)) limit
  · apply FusedCofactor59849.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59849^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤951772683^3*59849^2).trans z)) limit
  · apply FusedCofactor59881.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59881^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤951433572^3*59881^2).trans z)) limit
  · apply FusedCofactor59897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (59897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤951264130^3*59897^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt57857:k<58113
  · exact exclude57857to58113 (by omega) (by omega) pr co eq lim
  by_cases lt58113:k<58369
  · exact exclude58113to58369 (by omega) (by omega) pr co eq lim
  by_cases lt58369:k<58625
  · exact exclude58369to58625 (by omega) (by omega) pr co eq lim
  by_cases lt58625:k<58881
  · exact exclude58625to58881 (by omega) (by omega) pr co eq lim
  by_cases lt58881:k<59137
  · exact exclude58881to59137 (by omega) (by omega) pr co eq lim
  by_cases lt59137:k<59393
  · exact exclude59137to59393 (by omega) (by omega) pr co eq lim
  by_cases lt59393:k<59649
  · exact exclude59393to59649 (by omega) (by omega) pr co eq lim
  exact exclude59649to59905 (by omega) (by omega) pr co eq lim
