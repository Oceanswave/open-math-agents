import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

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


namespace FusedCofactor159769Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494587143 (-139769) 77400 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 494587143 928 22272 (-139769) 77400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-139769) 77400 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-139769) 77400 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159769Form100

namespace FusedCofactor159769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494587143) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159769^2) : False := by
  apply PowerfulCofactorCharts.exclude 159769 494587143 400 [(-139769,77400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159769Form100.verified
end FusedCofactor159769

namespace FusedCofactor159793Form273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494537619 (-10735) 159432 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 494537619 928 22272 (-10735) 159432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10735) 159432 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10735) 159432 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159793Form273

namespace FusedCofactor159793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494537619) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159793^2) : False := by
  apply PowerfulCofactorCharts.exclude 159793 494537619 400 [(-10735,159432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159793Form273.verified
end FusedCofactor159793

namespace FusedCofactor159833Form272
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494455107 (-11865) 159392 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 494455107 928 22272 (-11865) 159392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11865) 159392 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11865) 159392 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159833Form272

namespace FusedCofactor159833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494455107) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159833^2) : False := by
  apply PowerfulCofactorCharts.exclude 159833 494455107 400 [(-11865,159392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159833Form272.verified
end FusedCofactor159833

namespace FusedCofactor159857Form176
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494405616 (-97905) 126368 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 494405616 928 22272 (-97905) 126368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-97905) 126368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-97905) 126368 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159857Form176

namespace FusedCofactor159857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494405616) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159857^2) : False := by
  apply PowerfulCofactorCharts.exclude 159857 494405616 400 [(-97905,126368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159857Form176.verified
end FusedCofactor159857

namespace FusedCofactor159889Form108
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494339647 (-136561) 83160 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 494339647 928 22272 (-136561) 83160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-136561) 83160 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-136561) 83160 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159889Form108

namespace FusedCofactor159889Form255
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494339647 (-29839) 157080 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 494339647 928 22272 (-29839) 157080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29839) 157080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29839) 157080 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159889Form255

namespace FusedCofactor159889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494339647) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159889^2) : False := by
  apply PowerfulCofactorCharts.exclude 159889 494339647 400 [(-136561,83160),(-29839,157080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor159889Form108.verified
  · exact FusedCofactor159889Form255.verified
end FusedCofactor159889

namespace FusedCofactor159937Form84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494240735 (-145825) 65688 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 494240735 928 22272 (-145825) 65688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-145825) 65688 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-145825) 65688 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159937Form84

namespace FusedCofactor159937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494240735) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159937^2) : False := by
  apply PowerfulCofactorCharts.exclude 159937 494240735 400 [(-145825,65688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159937Form84.verified
end FusedCofactor159937

namespace FusedCofactor159953Form188
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494207776 (-89265) 132728 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 494207776 928 22272 (-89265) 132728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-89265) 132728 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-89265) 132728 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159953Form188

namespace FusedCofactor159953Form223
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494207776 (-60495) 148072 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 494207776 928 22272 (-60495) 148072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-60495) 148072 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-60495) 148072 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159953Form223

namespace FusedCofactor159953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494207776) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159953^2) : False := by
  apply PowerfulCofactorCharts.exclude 159953 494207776 400 [(-89265,132728),(-60495,148072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor159953Form188.verified
  · exact FusedCofactor159953Form223.verified
end FusedCofactor159953

namespace FusedCofactor159977Form269
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494158346 (-15255) 159248 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 494158346 928 22272 (-15255) 159248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15255) 159248 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15255) 159248 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor159977Form269

namespace FusedCofactor159977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494158346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*159977^2) : False := by
  apply PowerfulCofactorCharts.exclude 159977 494158346 400 [(-15255,159248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor159977Form269.verified
end FusedCofactor159977

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table159745 : choices 19968 32 [159769,159793,159833,159857,159889,159937,159953,159977] #[5,3,7,0,3,5,0,3,13,7,3,0,11,3,0,5,3,61,0,3,5,13,3,7,0,3,0,19,3,0,5,3] := by unfold choices; decide +kernel
theorem exclude159745to160001 {b k x y : ℕ} (lo : 159745≤k) (hi : k<160001) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table159745 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor159769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494587144^3*159769^2).trans z)) limit
  · apply FusedCofactor159793.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159793^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494537620^3*159793^2).trans z)) limit
  · apply FusedCofactor159833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494455108^3*159833^2).trans z)) limit
  · apply FusedCofactor159857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494405617^3*159857^2).trans z)) limit
  · apply FusedCofactor159889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494339648^3*159889^2).trans z)) limit
  · apply FusedCofactor159937.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159937^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494240736^3*159937^2).trans z)) limit
  · apply FusedCofactor159953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494207777^3*159953^2).trans z)) limit
  · apply FusedCofactor159977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (159977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494158347^3*159977^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor160001Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494108930 (-159999) 800 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 494108930 928 22272 (-159999) 800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159999) 800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,5,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000),
      (67,7,4,3,0x359c281ba27ebc653,0x10212106920041829c03e31420a02800a4002132146c012530010628001028a1c23a0121018804142e7081098026120150ca4c428432411220041c8c040808313596000b38118100081c6807436203040008023c8004c1d0aa000318648e4280221808410c29cc19200800c0a1020118900c8a42a449a01202415018c34182230404211426382a50529090105810848038a8440609005660023684290a8001982022600ba250c0211000555485092808400231ca0012a0f4080463f8148c82000140042300a038c35061191119820802301cc91c810412801106c080052c0620848ac94001ca04901e22000b0045140c88020df2014920a805014301a32044425c00a0401642b1400440c144104812441b201304449004e54458002092010a81a094260600da101ba035100800460126802c1a00067240d0c508220129c1002030c8d030880c299101002099233608220498502941504c007e001012848288422c02006409054a418c0426088a280102b0e01b528141000088a164600382008440e12a9480040d14011505829044131001a6001008f03a005c144648100c044006ba84004000e20b228342c2001c9029318013042b04340100c48303200600514940490d28258c2802724010830ce034a00e0403402842f0a8902610200201201d84e108a0401a80802a448d089010e35050228208450301128634920400289a10022a2c00090338248910140dd4008834022850227048113a4d801a0430040094c18c82e080000d3000000000000000000),
      (71,37,4,3,0x1164729716b1d977f,0x3071a520081840400002500b509441904044a081d00005910120020880c11a0804d110610880069611000a210104ca0c081518200788209498d3040404da20420404828d08181e0c4060800060202189e0180c040002216443009672805ac040a5120018890f046005000c23e3d0609620040fdc2c00c00491049688448025100aa62028064062038842010a010429400dc906207a0a554005a1002140240a40a0c81601881205008415400034200da08079300b10128814a91500da228411c152648d2211cd134433200112b84080a014048c1000034e0a2205012800a00708e07540559003f2481022400420004e5597084d00820da203914040090902212048032324a02041321000d423800824e9c2a811c12001484220540c0f480d1100002a395c4900e43100aa251724e425280482d806840f113108800134c0122032200201280700d4410a06400d2400994006922a4002c0193488bc812011138a200200442560e03241b03220c9761250088672180882100f518280d00800180a851cc860e483023284284020218410c190c06838350510185942841500c16d6940504cd4018206800c40148140100f21020802a00088510d62044042216093a7838400a601c88001d88e0d40017b11826860e8c083088d50418420100040c3a65c06092b9020215811131431528e212510240c26208010f40300161811202108200492060021980609c26e632000d04878610c4001127660340614c480842593a24ad42222040c849e1108b8845007109520304088801384041284a5d48050862a45510422253a189a80a2c0ba004899410b0d06322025c908f8308363c0a80c821021644d638a4110e6008106a800000000000000000),
      (73,35,4,3,0x1eb22c742790b8d135f,0xa20053031040072b1e910900000ec36281ea220813e0228240c592ba68429a422000aa220080000140029802204321021800695da0832221001200041022002353051004233253060198008910314c05039a001220a000020244080000088005000650808b6188e8a300700282100810202400003009010900c002024100020480228002002001050346c3c20cc2c00a0400084003005004018800d0d82800189042e0a31222a1803636820416000002410308190020018028021000080023088000000a1890200020a08109413c7a200a2a91450ad01017301300001b4c401b0b98104c4000100042810021843203304012026a84ea004218408014000201064000000200082068441002010110800881001a0600004420005001462d1401760108141400120104082800200a80100c0000a1600004168800d00644268e12b4609458033a002202da022002e600d148316a438b21130058008b4100003428000180400a802000a0810402400141408403740145a3140050002110000302c004088008440402004110b02080020000001304020001400810c21002b90ab20240106602610c20040a10004000119040ce86c01196c00006406740405a85144aa28022f1e41484082820002048c28000000886200080004200a00c002004c086041200000341020b63600c2a2246283a1048c000a0d858008c010050060010800102801a19821e1b160504002002000a2009020004120200180484048060000120204080420a00700628b88c3688085300050008800000811202000028224002ce05019460448800cc03065266210045065620022041000240042226082dd4b000c20426102200ca00140000080222a8002212ca10b2ea4d18120a203e408222bc0a361b800004844bc6a700104606500228000000000000000000),
      (79,28,4,3,0x130b409e755186fd2f37,0x100080352216220d432118a020240288d1386048406403083450919000281606c8086a00e1008244d0000e10012c1388b8098803490a085004007304a00054441d0050800aa01142a14d04020421c4d0b0a0200100651d06540d3280082a07423a0002723050100f0082cc0012148c0000d10410ac6804491452304060125045438c40008803110103223140860110a152264c000080103100c4601b8592820081943400268180619004f08c4a8840a088904009105c01d30d04081405b8d0642a20040044600849104992104f61040150425023928010000d703120350524000098a2e811840d022280a205108008c0334a146100883901a41019219840d089802051440226804c4085027c0d090008002c242028920040002d248920394019882421e082901004403284c03c1090248a420084a0001a2a509a082701263220400082a86140804020a6001e1100f10a0500082a0e2b0241a02012008107700607030c444a00a00a44c00485093388280698108117000890b1640010281d09a01000211454851001c180e44104902201a2841b1500200c0186b8b009049410300008020f803a9c30003310010841100042dcb95000c268071310c0281080501040025b122132e02403054806085070a80422101621200598084240808248082053874c818880a40d000252512e4811101002b7141cc801020a14c1029802161a40150005608204368082a0c240019291810200c841616218212c410a191082015500279024902000260009cdc4310c000842400c30c2020920002a08c53100188b00168101c4100214360c0049004095c10084e1e9010000c1190002584421870220d52011040848138084e08330022489064a20020034e84000740a8055101d9a04001241627240e0098002149180c8246104a415000aa108084006e948022100ac060201410418469023380020840a64402540088623250482140a050010e000ac003803d1d0822291030019420a489c038440008640880649290a550240c00084c8180c5604084ca80144160218c0420228883c2200a10a045a99430a2000180046cf4bf618aae7902d0c8),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x19200812032020400805b40842041d2470e0690043520100c88400021448343110290490000242a83283c201026b24044060444a80932a8446002c8101664196200131051848204001204e40100ccd0a00906e14151803008100241024668110484a1001600a400c841042ea800021168012110388308000a603084062a848041171808c80191c32140030d484a81812640535680c0300110300aa0c20210801a6086030140528083080e8043111210016002062500941a21e3301180002498c83833680a10111824892c08a00a16c2085a0384803880090002151e0862200102003825ae01022dc884021001400478080001e076817289210422220101e9a5800009004a1008908434a64042000f850001541003a1001201041104f0198401c00000e100193100002009b805568304083811000040ab40c01004090604020b08c634034424801063532a90090455208100004040e248e00450420f69e100108c4350205d2080882a24008e10340008921030403f002a12040417344040210804080965403400488040528a88a24840f804005d01230b0020841c481002a01360080410056080451084c95a8821542032114109001c438e2418c0050981800a08980848182402140464340d8410ca282800ad0028842581b80252d00490240029384af00848a002600ad0402c411100234402200454200c21602428064d340e05a0010a9000b060724502200429004a00c141810122c030c5aae0008281488894002c51316112a80049210ac2244890c404131e096000a01188c3411429c2407a90a084480103f121a0100086908444a301c030c24901040623600a000601c02c054a0981101887121612198146200008244454ca3021081004400a2025c444d103c01c038044120c90010b2004580140202441880830ec020e020940200709110031450036c8002a104ce09a041e8a012080105c9022c20f000064098c0805102430010143000800c251a524080b21140c008a321010825a1a30046441c38c000f260802a4c2610040083498c34652400b0002421502b2c10288314c1306200000892c10898c420901010a11c448028a4408e40c48122c049602210800411503080310068203042250b8431500308a401a842a028058207a42b1080a814069e200418004020049056018c890211212269c820000000000000000000000),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x418082800a80120232448a0400d200120392080831325518a880200a4583e0105802a482003441200280c3821203448060510980001882464c48f013ba10008108a0145186828c02281a055500608311041221002803e40601200009c208802248014b06c120a144041000a520064800285c80480140820802ea058414043015c02063515190a94c800c20061b602892262440f20518899894000b0449510411030cd399000c101003604042ae08410b0040824224100c00614a42010a410202082010548922901a2180126209b0122319690114004122198244040a0c204216049860410014c20010a088013006543000063a2201e1285c00a50448c1801910ac5006004e028c81c880e45909304080040023864404401b10e69e10022034830220605090d3ac39390040042521a4a4209d41000462d000ad4005678140d4014481242c38c6e0e08400406801c20855259188000199e4408a2a402009458026800409115048a60384c104500c118c100b0489230c024000942244d411409040192a0d2a048408c821208302308100a252055a4525ca10165200010100d20202c1a58b209051c08000c083803e12401051824c08000c0063012852500887e1002025a80031a16640810045882c125005008422190c6800017900e43085d002901000004b42a2070644011307022a16900000404a005d08613804f40000b184c2210805005241a08d10040813342c6000ad2020043f08805250a4063001800081920c50401243e00e081800081c5048268d2c1a020258040400025340429d2512d50252280408620608242098810902a582a4c010481441591221480012018624890680418c41805104190e032890544481000b200d14802012a288113ccc00008c4d2550821c00b0100108383b18e1a12409140158140f350015a8005a31000415c821292c2521001004e4e1ae5848503022060960220043cb3846c01101130e20010008106484d138089c098a0390030051a844c00c1891052801d0a43c0222e300006153006400882840021940041030c903421021828101120cc22410014404b4c622406c8232400c22c04a24895040208202041284021294300180412212081006841083aa1010360040418004ce5986044104549106800148cc88c5027811232248a036c30021800994a84c545630201d406101410d02ba00820814009009d0a000930025280041011428241b069400922008821c80002403013e00a004224104460830055502c0a2018a0b0c51402884080042ee407891931208c0000c845030091602420e180a0024116002092a00d0403e0d12802008a8c552646080824e02400258010289126202400a800a080c100000000000000000000000),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x18113c2312860b1098161187c7280c061f4018b40c1b00fa87a104051b100d65680a12dd0256398003c00a780556ea22042c0409580001c5f411000200ddb08ca24002640d368e880104001542106808086a040ac0b0ee50158d88a2a23560200185b20a8210044e29949c70916a91caa8c0090c450000200007891621b0827440ac2d105209e5c5168929e312b2420000180064002154080f450009029202400200a66440900622d102000c2440000424802a34d328342371706c88a4452145010b110801081208451e0010091d02e5361a09930a90ac020848e032140e120220a6084004005b91848d41111101600001040122860090500001c619404088d5810626d0328d1c01883056036860002851007825102000ad586768648471010411055a102229947942d810a51141e0c002a8d0c80000120c44620926141a0d9881a4698a1440e5208012480000b0202398585060081202a20002c56c001404922082014032606882882822400bd384299121440a42d1061b34c0909c740cd48851490329149620b150970c818c021619c48c0ba00004090006180b8841a2c1290584ca300d63154c0a33584636d0053003058616a00058616002310202600602680234b006408150049000109a6082080048c440004b288c0a1d040da0410144400c048404016c008802880692e120002404101b80f00a098400c402020065882e050d1c80670293285b46cd0a84005a12516c009cb0208200243c091c0e446080000014fb0070880800310044061e403b855891858c6240c003b94c450850d4590850c98a6050328c985084d15850851194ee001812318d0c48d50ee013c3011004600080887006f940000008311381c481e12002082069c801b45242d0010a859b16d0a64a073009c58503a08d3002020118010c8280780ec041012000243a4b008a008801b40101090180111404102d8105c28188a6900011189000820832c84000490054081300696200b2030032020462003430d0002b430d060065005b6310d662819546358062990d04a41a2c108e80c300048100002e81891cc342018c0987485468234944a604945089598171c8481966c3045a128114244ca10e5e801220a08a08b032601402082249014001b51a00022a0240803050d0ce2020680000924008253811428cb12c08cd82c14324823111824000009858aa00183c14452840da14f14ca22042d504410404710930b730d5a800204520f00450a00030b60350608c01c58a605b23040d58881014c31c00005048030a24010400003404444415890c4ed0010010832822024381426038908201a84a864c82c3653a05c4804003c51082408400844684051425112889b074762160a65962a00921000011218002045a230048113328020012024a0480051780815420013000c00002126a463ca48b451d3c825045a1a81172086c23448f000020000511848018aa9c4ab44871c94ca39100420a826d0c002035622a288d8d4053b8681a8102b08080b04215400104008b8b658132001229886dd8020004417d1c0000d48101a10222bb5500f2801e000ce35205da4280b5358046c501042f0af806c18168c017c30180a71f0c4340c846830a4621e440c000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x14900380008d8ca39142092600420c0046414210e306480010e0608030005c3042350808040480134050160071128122890dc02014bf141c282092720020180060082c406ec29082558218408612411c800044b05801041050200b40089518001548280112009f6402501c4204544281c80c210401508008a0029540ac009521014842d010108100120a17cc0001024410001d29890000a17000e1c732c8001a1001152090928003c702908a0411a10c41524a114a024ac04000490000431d0a0300030878944260232025c2d1900887000c1058102462450040002101f1c1800000978e10a30590640800213004f9128888100c08120108d8413784c2a10e404432a612205a80101272834300462808013448107221082861a0101847993804104c20a0ba10094600102a809ca18847104a10be22210a0099180401020280114602882601406482c0c12004c05245002002486424090409a854912040052150002223020c60008145400144544191080612c031d30828882600c2909a0a094f102a04800406099040020204800081092d0d605b6a890350b000c513010018228a809003001bc002b00a0064008918080020642a518111102025000212800c096665434d8841000078926041251104457a8024062a111003010438f001040808206802c3008a2411001a04036478180c0202c220105001018281800810900100508381294e10246059802000498882008648c3a44264022403124a0001e21900c04069060090ca0a0100606082804230188f0418aca30052415000402809a004403817404a434457040600108a881609428c464024c009110900101803129158a0860ec2088b1109880000840080322e480b2208812400801240882268093a26008010840008c844688821b830828d4484600c04004844480192013119a1483408a8840030107511612101740e011002c80a010005416500629a8c10788c062100a08103004028298480304b0101805c23c0002924601220132112e10930802088c9000200cd031204394a40e085004004840800c0a0c04005040221a020180c0f1360102c004412288061a00b0208081040078e10406004442a305200af511044524103248f00004108d9615333481800a420004202044440c52a130200080c488013002806a001ec00600480aca20c004064518006856048ab4d03585a484080009020200105c8301000902a047948282c84a18032088a0865c601a43008448115114001514080031820622200054250010244950ac8104812130920020051250190024181a09301403208a0314400a02044100c4c802842223e8429047108c29c80aa04003148042e82821904100e4cf10c0402c30a08422704091640080a31006160a7240400ad022432a611013842a190f6410d8840240818040888a44f90064200081304d062843874800000c1c7c042000100512712040d041800708804c5a1d202620321148f08600060285c60000049000101a92029442925491842c4102884a071e000a484825440042c0009a671c3800740800048ca5c00041120400019f428240040840405a109404254801a8154a0028800854010421c09c0a11510211c0520137c8004400a0954000c5488016802050410400d069100009c412430890c20d52084a1bb011a0803000c02002724820a1c147e940201d848a240a447003405016400801008085621061d00060083038400093063842141310018210432482144e298d88000e004941391b7f0d30552a832c3fb6272),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x202c20799052444918120c49000c0824d0a400974169083184113038810038890c424000042c008ad800ca24907102c4b00800c14e0011104180151000212341812d080748400100000d4268416a0012d884948404010a0b07280ac0c453680822d0442410412850222e02304d140a08584042a80198d4800001030182128940a30104280099109080a424a041008104510040289d124a30080080881110800b8bc0039851b2111c4408000184734062904b92605c841b300288824c15041002a2026cd00858121905944800c22582c03206126d1106216100049099002604245ca00c0508127320441460918240108011b44da860028141e05310c2202088002309104104012838830448048808a5802100320c4208224149018014042c344aa8c4064aa001480220e881821833038000300004613120009125500300c412a28c3aa8404003a1a108c0a28245c0c10000b10e4e1520100058108043d8101a0260800822a1c21a15000510c0e146ed84f1900004101358681089c50d0080044262420029001912400802c26c480320a0841cf0d908204011680306080262001844e08147500257b021c0845a02058e009401041c7184205006050154000128488608c2414128000c942010861a93d25204002501004602810d090542809030011094a2c90968a6300a270808c02124024000c320590028020640031021740011070380006c060400428655485205a9606103801809201008212440256006cd08404190002a226020880611600206090088258400f0100b012400480b004040c0010ca589100a182672051010cc6440520850140504531003444320028006a054404003c00401400d0f000c0d806d0284500923809c1c01078104280800c32306313902a4100805980b5540221000109024646810221220020d4ca94429046806a210006144104128802203000080004509a05490740119701a888003316804c262210130057142032201ec0204b600c8810060a088c4c011200544022090a0083b81a0d00054011814d4528341a920001de254000a72400985116014400908424b5219024004890080c2e4a685084056b0a0000669020a2949210412820000643e813c021622680a2801804408401081da750053c10a402400c33040020810052a7040c408008c1e8c800003489ab2d40240602102196214010548008a81015020c81011c40804a81bc0f40401000006292a0c231e0108209004001182201c20310a013138522844100942030081208090d006100190210e40a22082f8c3181a200807544a02b0894000800304023000802c912081088812320000101014180c632d41a90002286180258a20230b02c110660020a30050008640341f804044061d0040006852820409a4900043a8146095404c40015828811404ca8804001490800a8503a00590e402d0035001910078e00c800a089cd8201c821008a2308e404786115636080a616060800100940120074082094800430c8a04412500020b808105861380010000167253024a1002102161001600211084888c0a418101004c3421031ca00804003e804180010000022560e0000446429391004d00090438000010c0286708a1e04802002680906878a81c0168c18100806c294a0c1c150c8201901523444800b25e600988010040138809180293001013250110408aa308002601420209110a00144c001198100038802a8550c21058866e20588002048c0618805020d342a01471a804e810100bd20501120348010021801509029742810a1284c2a0c00222439001120048001c31418101071801020240801141408065911369c7f16eea4269bda889701c68),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x910e800802a2402530d04805240a2002480a0036a20392023006802955050142e8200014422a1480012812401404097d29024c2480000698402a4002038b02c2121408460a00800682650c044212084b20100847814c04008d184e8404084143004b2800004440270ad0883001c3271430c7000451080001a4c40600230856002820b11198000682222200111e14448203038ac2000303829010383c9e080410001e230a41902048118402322108870083d01010b00017020ac488402209004a205602044d1010ca8024066454878160420490010058400e8448108402309124001b131007414a00462e020880330082402910c95320048a0838141250000002084c6813c144312000504e008ca01310920a02100401593208410e20b62205080e1008904180508500802007cc30a0000074c98a0414201344008b0904200e02a984d0bc1c14808a0004140404808050400b19a48388282000801d10839404c001a12648090080494a218aaa020050a0c40c8124401090e480025690c108080421298c00e8403c2460c244484804841080080310a0082c3c6482044b08080122a0180e821e382401120002401008004aa0080ad2c00aca80aa10a005080a4050a0a507186408200c28a68002000465a7b01014402c459a80008080001d90040db20002026000200478ee0ce21e020001280ac8005002260493321842091080124e00a42b102208c409832010291028d0620822518080c8088c8000ccc69880000688238892e0004b800186a900192c108080570840045408252000464841a8064c40081725000403268142831540944084288246010940820e00245a80e021002e802044160250104094205210c215408210865601100acd4000086c4480600554c1001681a4d93048020004905481088a5808b1a04000e228020c2010c421100202482044c6c40702c00c02c002319f008740013c00030982658200009410209105c20e08102002644f5640010c420a11016026b045058144000810891080ae8180021312a0002407c40209188400861102150235460114100d8d1a001111d0c5280018008230448888101bc100084211209028c4502000804928010e200702d68494b5d2822a40000400011884291021429820429230810b010a14220110a0424071c48040740b80108440808184182040889904316294c4086924a32141020044340c00040440810a0e481180007ad048801fc300265014100c2068020220805800440080631f2104a05224041000224961132414a901844882c0c05400500c0020614012a4335648509000286c110091d008010a380220400011d210c80218388828302ca1000412182474802818141e0104cc10000998050a040a21a2055024111030d2500812400aa0c0c12982582030444110810c119882c06410202386024048001829040611000c490010069d50164481820388811d402e20015004200c84008c28204500a40bea80108060090d2818440340e075008202486b003344d5020008085018010021064005c00be082a800e814088021e0231c2183280204081a0981a80028404840c24206700aa1106407901c03801250424048095110a4a1606028805800981410484a90a8005c6009152201808040b401401101d06162170000016a242483300c403002966018806010808026c9c43a080142130210041010440922607012208a88a30890021413008fd210a42281800040410265934c001700000425409878c204d008200c02024402d032010140c40ab2c004901206030248c002201864480298052cd0a800090a148e80c0808050002280ce140010821902821841208c63aa2051c88030019090280701111c060004d6601988091203311104400850326084a0812155000384022a51ca00006c08041860a800484c8c4880429810c84810a2682000281248664000860022847c230904182898ba0c482c2101403000800587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x180013790c2500423221170816100a1904090a222400c092a00260e921408612400188905d3330142516e20108a110090287a0441644501cda1001200101d280089350a9cc14238831211080060120681920812a1a510b9228322840540641002800c040091c600e2108142b21b8502c02506640060454a02118e4a00080803e003c3090150584206808848008a801600b05125952146304a34810840612111070039e4004008709e12100c0001844b26a1652024453288a2000020b1270008001a40a4722c107482830c05908060c494742a053910300060a10c1002965000802a480a484131589254023042128c09204a040b9001940a2030003000144d05a6222b0601314f60b4704406020248322011240311c31840133a15101540021bb8dc60041200620442401c1123c000a2c15482045101802118144440aa024841902608244f0014826100415840008e074e924508c909c1a255c65003a202003120810853908f10800282440948089e11802039005084be942801c42480c1451910012d88211a2dc0802002d869c104000116e801122204021298908525104508c12e250013260a080024241112821a200fc8003a83144042203068d430402041630035910ae5cc008591050044201908500c8024b2226008038742992820c4091a404029802f854b221030020118841480c2082325a1401c034230244265800100493c009c1e50006850102100a244e9120a2124c40431228898a10006000101af8b80b5016216168002200601400e1078441c2c4140381640400410098281001d005ed120024c66a240c20020a204b0b5a0024105202908ab2810034481b0a040196a8c4408a005364064478410001818170474003006040304aa38600680c305640104580003e2052e230460499420000f84b2138408c846680082e188b0000484218224298cc042228101c0010001c6350cc545800c14209128ca82200a00a6020b544025008184108002a2902983081b2582a05154048082cc0f01004008c9880100407819a08090154502a0d26c0860ca04a2a0008410c08052011568203280280220a98a4482141800d151985631c0004001c040a2210198ca1220c21090000688c7a0800b31098810e42690f8000214c90310623a5023e0000d104012506180b0030e2a9060103006001f10740c0c000410f11301365002881118ab4c010286c09160040a68884a0250412002d68690228200318122b319200245bd005c0040a04804100101340e01411a1c110f0438014030022000b43423405680e8fac040003000428c88a2461011924228244b9122804204050b000d3c1c801e49004000d321120621201c0142d26208218094108c40220604226950fa00ca01012c4811820a4ca170e00803222692009805084c0211005044d08019d3a844d2006341020106158b060221011460ae0009f8022c20a4441212000928326400523a4188510452508484a420102224400bb440001041cb4da0020081da2c4208da40044c5141809211c00a14be9085004e0200c43c8809481120a000847884e508408246002022e00531d522c1c849885124b9703880010d4100430094007912083204c109202a8111140c4200c04510209541a28001ea441c01211023002410031d8eec20015404542e64010c61c460124402260920203011071683794640206a2232d0591400060006022814c004e81029024818a421062015248d46410928092a00800534a0043842830006044e502a171491830084d01860a097041a2712812c00000072468200002288a65112025342b26910c0001804243c8708010213ce0070444243010840962906214254d24506803400a880090880b0210d05404861e003e00808002d38c4202951030013305201a050cc26a14084238031c480101800a10413015010a260a24e8452c2a40024c0b0240300084424608e2141dca85648800a5c0400240042d9c0511341102f0a0480442884023b4521406665d0488c0012430814243832002a4818012222848104c28443408744226210052184f64000c8ad9c60b17a4ffc97a3418e6d44),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x440a801caaa2851554e0054088108848c88993a00005c9911312110b8088300808e00001c4040304407001018ac30b4909092d0c35180803904028141d00000002e0a050082615000b8180148001280181d000a8140c505109c4421088e422828c0a48020c228d0391689c0b144304012400a32218c89830644c611314009504004022b10224408d44020020a03a8808cbc020210100f4c4045704044c2200011f000f880004432200c6804e0980901860240641c8058d0c420342e4806426012742c0423084d8300011b889244762000306c863020a9003681891816c0095040c644050090101134b2202024028088840a0819294b0180d29498105021842110600400ea15c008018221080c480420288c0801031140420123180091234010208410200b12240060815190102a983c195408098a81083082588081004c80204046904300002ea434010100080802c257400088052019804b4b4b4806601280451e051208041f0810f8201048a078840034190a0110c22014260b0008021e0401820bcc033d0418020784362c1001080104308200420020d1a20c1c5a8b4200000042d15a38304bbc01402041483304a08100a00f7581e0018a3910402089c51800781a003248430060884418030849300026860204420012480042204061640142011058c1080420c6822010a030042893209820f041904c914200e0190a088d2001020012c4414260008ca90040600500a0060200953100100282049940c0c0a648105002001484128084890009121014821281e0040250c80c34b0c04c2900801f58008012404123c482024801001a00423009405302103280a40310802810a0ccc850600060a133305081649288028401810206008500452488214012010c50180a30804802841040400f082094210a41043c0080800020013511062946088ac800400029003a905404685880a82570025198328824410a0a50508224114c199e8ae1100320040801300221d45e40d52aa442410090082422554ab020800a042b1668cc59a3508140041806020001cc025a403380004060162908b002004012008010034425180382fd800c00a05003001bf41c0201c17ec00600502801800dfa0e01c5211600400802401002006884a3403010000e6012d2019c0002030081001408562cd198b346a1028008206a9552212080480412112aa55813d15c2200640081002600443a8bccc1944122085052828411208a60cc52007520a808d0b101504ae004a20010009a888314a3044564002000080801e104128421482087801010410a0090086280c051840240142089251005080302040c010a008a491408506664283000305099982840b0084601280a604206501480621002c004009202091e241012400800d3c00804a19018696180985201003e0a4209404244800489080a410940020050409328181814c9020a0040046548020300280500301004a988003214111a4002040025888284c018021449904c107820c82648a100702840220b1821008418d0440214013430102210009240021102030b200064908600c11088300610926000c0f000c51c88201044e28c003c0d77802804082906609410201401ee9060e2d45a10000002168ad1c1826c582002100208610400840041a3410f0200c105e6019e820c0103c21080068321402218440284c1600100f028904020f84087c100824503c5100a403300969696900cc025008a0017521a008080040401612ba00006104b1010200990040808d20860040a8c808154c1e0caa0404c54087001224680204108204016244800c6240210144604008188a02100918084220c00801d42b8010030442104205040c94a580c0694a4c082810c880a012020226964404048050111181054801b40c48c0b6004a8206309b06000237112488ec400060d90862101a1724032130093a160211858d009c13012030c0480c83900b1a02261100008f8007c400022191000751011978040420201e98808ae0a820020115881122046a201001050801464431913060c898c2262801240106114681c8b44e058a21820092818a0a21388842111c8450518148a8005c0c00a40009400c0e800543208050283a00000005c140a0104c0080c56185a4848496861a8c040170110601011c000038808060880e044246444c9d00002e4c88989088408815003955450a2aa9c00a8110258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x600700449401c00614859094042818221488201da08030984118022150a00211216129a821346f0900200208004a02840910c0e004020351cc806200050241c50e01c41a218c206008401850c2084a21840116010443446004010d321457202b4a0140010205a14ad0140c4010348290a86921005a025400001880060805b8620101c4380a2060306c401934012002110074080150b009c42c0340700c2212104502d423ecc281400010204100488e0140180001813c82830098188f9210086c408619400a110b901032920000028c6738c400891028080100840299640374001488002540880184a902a88051064100444014e12401000a1164000cb3b10800c028400245822f2822603140412016840a29080150b087c8004486001400451081120602a748e49d01000a008004a9090228151288400a811128470200c261602088022b5570484a08804120000489001011008453100c05d4505824601a0b0144442281c4c008882005a28a20562003900021e000a0202be08305d0403010c011662060000ae0cb502040032062b4d01080429621c310000044010320622811060288208190020c99a400d16070141585407018000260e18b080442906182094254004c204120914c1b00d01510a0082330c042222024111880c04a288030a02a22804021910845221810389001002210909a08011054292692a280418a004512400a009260892a98244513026a822052020e40128088041811c202104434100c36a80a488c101724000000211ee83000440c49204a00011188451a8721020401e00400620ac01401d410203a1921a8c0018104003600046415102440881091201332120204a441664184104463204180848660091b81064040396420d0025040026b0040304082491262841c211c22042060400804864511111020c58540190410020415a200366489209040690008a988098108a042181b050008002550c5224483c2ac09060a420429440065202112101018a60660235210000348021788452c8a2005a00001441a331406000227eb0020028409fc8008000804a802540092105c055a283042408005222b007822898116140c001402820221808144c201089059a8003c20920920bc06c5905100010048081004c1168601004c9980250d0858089401200b429200b4840442012920b4a20c40402c80ca0401000441341d300480002204bf34c60015020b102b11e0339020150809422074a00202148a054849409c0221428a03001c01c20420c1982c11b2800038d0000200111109b00300b013632026307823130300460800c084a52500780018260801091910081022434021c1881855240640e08085204c08864604a4408012a0102632004c800211a034c000e089a2324100808108880624830a618263462040446e447204120319191016b10000080030834a442020923321a41208084c8087300010c38020049181810318c6284605008634446024040811a40084a85610100185e98000400284b0e1a81804090826092030380590018a82580514444000400a040a08e1e801e0600380121000d22086010976544005008080b030085890008111d2ca003080b4142038a7100001444a170423280400980001fc88009003300058882a40db4411aa01a80003000408054403cb040144485a080089c081056011a48812ac08480520001402520d849210024048230849018e0a0905a50c684c75804820520600400008150b04440b00103094a7a400900b4800481042b5004025e32a0140004a6426008247200394100c00538008043102182080861e440a08415110c05082804505440229a924481001700409215a0c0c809084809484880200100d054a40b38524027006a10204085099e213100003cb0a1821208201211a06b40c0003018070b2003001a420e10090203641080200e044e3c04881488090282e064924101a8104d006041002a84222280431910a50330c06101840000042408050f49210296742000276a4c110b0220a141b0e00060389860180010002c10c154546400551410459024c202202051048a20401154040981904f205502810c480cad54240a0050680810407050112201c0020aaac2415546500014009840888129613404900251114a0a008e80018cce2022413900802490421003032ce0c4181009802009818810440c0809b048c046d000015c804066043401402a70b00f0e010140c008da5010010040ca1e220400112b8520420830060c362482411000203008af080c20800712a004d700034509141083901808a200b0032000809800016e6009d48c00b3a0110a1002030d84141c2000433885320c210431c201084d040c1142620110c404122886712403808101804022924412c224001080c90651015c00880ce441b800e0018200100000212100927ba83d92d0a006088b810c018803c04a08f880320120282a191020400cd812004658903560045b2080a10a2800844a29104004412881d30cc0020ac00060310c846203310452400110bc892047882500100c0800d05022801d0a2837004001006a07881414124088080540200496042c89620528900228400828b038301024b47800aa50204ae082860cba14108044840620301040d230d820d80001ab4004000a0520a404003a906900088232051842c0c1080304288010241a941a12000e00988860c10f264bc020205100220089190288811201e180a540862084811240010d222404d4e1100142886a04ca60034000540052300069c2d0400003a506020a206038368d5f663be69680e8fe96982399054e8),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0xb23000252000b4468851021f202080081004050508a88504402c44b1032096900220959ec2b02002610018806180888000c309500106051006080880c0008744dc041b22301820d10a12210862000c10441035004208424220610804571a06202283502b48881014818044000a98ce040051001a200a484c120c202692d064009410800c01a000685065281ac82c0008b0910020f00808811504764092050004c16300250c81220030ad914011940800460140482f08098002010e50125100111905d800010801189a94822a19240a00a0a020128286d00b8248084886c00c6000910151002162801a0910c09880d404011a1010842110408b100063a0f010b0026422208810243171142d03224092010020184812a03240d4c70000360428081022020e002ac0c09510010120a121482480004f9219448850004a310518a1c001a441384800208e1580098b9b0402302202000114005052280210044d1701185384021200c820c151142180d840c008003070865400036c040081721812800408061c0647008c4360484500208d948025540a0040e200835018214270482d8091088048800112101a6080026402088538a4009845205482041612b6000001a18118104140e9244120448105300308cc9194080212320454a000a288002690348b4220412302e04001023808c5a8010046d154809d1c0100800050280000c01dc34025a04844240983045805c5120b40a10833008008c109008390800f10b1800ca3240224124104080100426044524100409200b12105d1a081584800008e495246a0c00211e944a08008080015138840c3e5090880040805224a100102028da000c5c2018b27c00000a00800250101086204186001903a0422160a3850412002e11590e0a20007a400888188038029180021644c05188490992a61000400083000683c15004243296104085602240414001c018418b1014046b40001e8810810300ca314490c0ca0b801c001a0820000812144858ab005000017288a02110232640c084502482110036450708120520010421808011b2215c00650200a21c82c0027017914042126a02209881184800400050112001410305b08c820a085218640860010dc0f6a101a10008022880c0038a000e84400d4a105918180544208aa4100c80e1a4085800a00404810281b0a414087002200f80d801a204858060108a90020b00e8640022610d63400491020828900660d00004095101c800000451406ea086b45a0083101105c2024e0092119000088042401042118d7481c221004854301110844508e04250403108060008a88260d104000009400c45010c1198612748ea020230a00d435840109a004020800b9050a0144008241a620108009a032e310301821608a400a10c403060006ae0008802a704a48021041604414800205214609215600001204120042dc000a890a01411ce8940001c160ac01804420916402c18110158a82ce020008089910a08069400f0241424510e202116815b580021c0202008204402f08d0a003100c9039120a12c010100c1133011450108001200006e532b484017828008704320d4d121010001400a02300e8481164041142010ed8402808240641520100126200011c9098035202d33008089105010c9636060148280961180100a0222481520e64006d820482094c0008008703000d20470208208a80027146412004a512622281681610582a1020a008201a640741180486224008325240a08004021b00008101c40c0a1495000406a211a30b09a400251c6024100150c093004085872a8100a0121084c0408c000e180107891062280491051c0e80420001189006320600014955400885000070222d82e522040a38020284c1002f024b5102a40a001009398860b858910000c020200108312880068a2814001007360a05806a112901121708426100002e6c0b821088020c00d02503800951839410182009004200ac6241048509c6e002848982001042a0048871624022100147256405040008051908540a396a2001400400806860180600fcc025804c0501108301e864120208a1100406b0b80010c410100cc5022073022c4005024320e40861aa8300000101930c0096204044909602c812a2002c020682a1c20042988851400a800801581c1134009041ca300000844a09066400301116e126001c0018c861408314e01109015121401860808c0613054408d9cc860c8015000028017400c5c0580808030b4c0400388121002e140f808810c0d21800022024290080cc0704803401210ca065000204427380404a5d02108020d00562000081426221a85004243224002430c005440a03945006c0592040290a809c30400148339200a21100cc60400c110cc50c85010880060920b6045a100c0ec500810200001110e39020011054a3a20060a02025040024235c600821202802480442818419ac140868228093010734440b42000040c10224b421102884026880066024203824c488730810185150380b310382040400260009748042043001ad0910358e000000e440e8060004413070813884d0000002cd00829ca028004008282b4130c8840249202420516040942043209410061a44228860cf0800680038a028d21a059040884480c31200102027000413000b8284a48c9144400312c08014141164282491140080506098c12850884840184a100ca06a32020111c021250881840840086c80810259476a1001204603013402c00500094a40c16508181e0c8a0460a00910a8020010023006b89052a283033a00d00100028111848140940001024194449c1985c500a0a080841a0050400080c08144e01e550591a40040620a100090a001443204ca0610ba7400181010219a24844c2c013029920212880109a28c80422884802400217a048088087050901144800800493ae00800216241c481928306001740000130452a0a60066215d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,3,2,0x1a74fc92abc21827733b90610f5524fcb97,0x60029340299c901d1085d212c8880005a880852008a99241c628213070541040089900598310803c14640100080300c022811b1230021086c10a80189910d04904007423c0110010300820801843a01860a40c90885040800450700142c01028015602640580800822120148044a49d2f424989401888451e061a1c08029804830851c00401b9803620c040c05801000c144a441c434a4b02901f40802e24000a04a016208102920902020090c4110268040c262c461c00132518978044084023000008c8e40074a08004ca1000300125b14408040325a000c28082028c830a8823a89030861a020cc1000a424310968000c80010a41066881a142232ac060ac2442d5200d80f90054081000a3b0f000060a5036640a04800441bc830b041500301945890836080c00bc0806d8220862800234d24240001015b82930831614d0051c1080620055ce021020019503248200209102040d80212362021402003a2408340a004401030a0238481e04a840400187920884a03488198230001c101122809052548000628841702a0c04001a8c2201214000082822109574818081022438c0070344200888520179028209e20000412c536044240210022428660080302f52c0e12241020080400180043201421138380181511032480348128580700820851008880006308808408091c8bd0a653000a2009c120202826239040a40272800280e918a881080402111900510b00a20890424019444412202b6d02a955040000e809202995924920042904000101460440200b3ac6003c527840811888410028004a4c624010899b142080808440218100b801024045a38e0120345201a0234000013568825022220308c0008db0060e41803095741146106818e008828804008c4f9508130414800d208490173353428054a00150200b2858102820c645615000300608180020058442128020801308802185a5880060351010216f20209006103cd012201004c0801008001e15046009e00149301200821a010180009401100a10bf086102075082611128c20280c204842c11682504220914015888000000070d009834888200054004a026061091011040045303029cc0100c90824034200c045c2019900140004200220531214812188100700e0375c481806c20030188a8112414fc41288580210006021210c8350148aa090411028000d50422807012011120d500a028b100908125d01020080000602491624401161540810052000b0c0040804174718070d008012000160011d444114a01500490204080048489e10028040042028c6388429c18002c609204043d82150822058a0444a8080399005130105016804204680100a504280302100300c4060003090b82022a88501361b3414171008984100422499c00022510724434a0202b1810800325c00430a83208840c40a4840200dc87aa0c5a0300501980002019080b590405891903280403202045940ca8888214a4014280486a40680110c1232ca2c81062220d8cc840c040041012a0431239c8a0c10000540548e53010229051220904900011050c450c90e1049080006400840042b301458506842100081842501200091e171340d00800156244105582608208320d5041123540008058164743c48003405210c08004210b050d14066a100108013000084904384985118504400049048224104a20406538950150000418289ce246102a404100101810998d822230409a29a624184400b012b0900a140129420888a9814d1820260100a604c48d0104d68084c0200008c0500602d182af09d8020109281181088260a861001d26000840c6a0202961127045220001cc922100410c88047414166c3640d08aa2020e8486000301180600420600a105280400b102100b405040645004ce00808911028d022085420de101024831a000c1da108e318a02100100a0043c890900081020490054029441115c4003400024008058700c71741008100186800250040815434401123449203000008020405d2408480468a028055824440240700a210558000a04410402a8940560984242030004200d08a411f9412440a88c060021b00c091d760380700428c240942465022002100014004cc021d101802160120849804019ca06065100104404484303202900150002088960c805870000000088d4014482210520b441a1090218080218a44432085702043087e84280440149000c0402c20802406494003c80310543c000804008190040224059e04300482027b42040456030008d2d0c2008864008200a42110d002000c0830060005435131820a040c0a68020540029500a165667404908258009410640854f918801008a088038c0b04314417548600c1383006d880018860222205208b564000016202c02516024038e2d10130400e8040c20110808082146cc88401231129000a0041088c40810f251e0031ae6806011031404000104a10024924d4ca024809800010554aa05b6a022411114c0121048922806845004c44201008408a8c4b80a0002720128104e2320a020241c80228006532c5e89c4808108088630000888045082080500d0a409600926044540c00e0e442140271000c00100802041224381a57a060080330a12200420121103651a41000023c820a00f4025088802116070018e12204080c0977484220a08000142402218ac0010182a074108a3000095250480a244041c000620cc009602908824f0c001010a903c090e202864401100281608122e0020142023624200d8102044820020926054c002042039d5002200841c5005943460864a0ed40400012125962000a308220db0081e801808360848d14c0600541068609ec1100090281336052830000786e280040815004f80d80255a1121a8301aa622142c08b304128400098000b484612128004198202c3086048ae208a860d8a02080a18002d26010081146d24006000429900082970013898800006201081100e48c5264001c311a3218100b204411848028204824a040823402902800123a00817c00a06929611c1129141800400d018101823600cec01001c50860900ca0081c2c303c51088c0148c9217a5c9291009402422080088d0132035400a0401a14007051000810508849812830c02e10c0082080604004401e01700104905844c8c00a841b0842006246d40a201806008004013141e008460cd004c080104150706420a31c124ca880250808ad0000889a425d0845c049cca0164a00300258b036d543de7d88cc46f9ef0aadb03468),
      (139,84,3,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x200552244b02040c30420217900458a504c1591308880200414288b04b30810110880a832410c19861200068203812100821c42a04480090ca000602a1012529025244dc034001500026412b002489ee14413051100040088a129304526200b4008880803107099848c9a028c8488c2000017824022001007f8035840007010594430003401d24403c480008208021e04c118e3403820b005a814104043c50004081555053800d228110382102002aa00311341020126280be4018280101b0025c941880241980300d46a201024015200082921078250918024028800b30c6010cc8048e24048b410821010c4110b6800911400080ca242900284021b496c026502000b814b802c2812003401600624aa604104180a38280801a04a04a21402951d890004400ca00043c807804648092885108284008b22800022184829100810b400721640a622c0523c12e800c02464c07c583884040004000828200e42800808e09128112299140500a2908548010a8840a08a040800982ed401014d044586000003711c8875050425803100022048c40402a100a1804923e8005a01230072d414c410010302981038102401a2014661715020c009889565000826948012080a140002011814890624001c22c0004c6120ee500a801a0100811c054c710980400c23232224080414b86c818044100005882c45a080ad1a1500891010890421a20849b209081110849232066120102000d892a94a84c00010514688a0002110901146a6b800a08204c40484a5c5b004210241e180926000202482102100dc01010a0104411d0a9096101b80060a194254080c2041c480082010c06614846500cc8c202302824dc00021e00088604d8822281951000219224a2449848c000b14022452812190054b00308508a0c90c02408031d0498800081008f401524827018012228324a044601800033390c49690c0a0c0400280002844632894aa111880310201b80002074050001110284210404368034ae298608e091124314816114800aa802a0082e2141020c026c008c3c301018140446c40040132822471812428048e3181106c603001c200000d1430542034036090021321020708a070408003042a514880916a0048113009683109104c200000034c34951005c870f82042110180050140540c12a0044038410a078b50305004118270e04001274d40852401a0202a000d008928214017401406028a1652400235a8ca24000b2080e3410850812088122042640800241321085b8804910148984101898a402830460041284480008e3ca810114548801a81804a10a4c80b89832800008b380216a12a020c0890c5000791200d20142820412b010844441104ace1405810302c400080c0141899e0d70009a9401090012a14004804018d4141420002800d8002d0309a20c61262082c60c4050240040d58450182032250082811dc0c08210004a0002a0c0586182331001a0b34080420800e041432640c0c5a20242940008146191002812582c10884c132144010b00901354000600c81e350404107c24c1840432528c0000003819305a08642487840021c0020880489c00504c004a8ac6a881594b2c2044a01c0c000401ea41c1400012c011100804949240424810c4c044a2053861a170092204a1e00068031104811850046800a0800020824c007c01099624700e483001a100100a8e401200b2080359c8023a07588e84000400086148a07b11a410202484055201840830840180001451a1d30c410a405270208084442041c08808c020190ac519301020386010900c008800044ac8e589b02440e0a00a2008304470268110404f0250a02002040010002c300d8d220c9c86184b284600c82028010044449288e55806080b430c030212404812081092ca4820191084da11401151448009065c911c108840002008d9a9890008508a616528d4491a2100004003048543ca0001a0c08ad1902a22001100904241918281d2908068001020045a080246e03216040090024200c01598a52400f43842080220a9ac058210e069300050102884802a108092c8c8420000ad0400880020867047b800330599104840d2400009620ca0911814a07282030d01001082800400c70280b6165200f0e4221400908a0010218143100b9145a02200020a10878025040e032230ae900802a05006c0821004ce20010009abc0c308300045404162890bd8400910488804a040e4c0c15010171680000a20802502710323a0107caa30086432028c0484108981840000122c62400640012268ecc01a080041190060e0a481401c02156445a6800009800222407218c08d4042204022024e0985c2020408c204002b84744c03604241400056021003385508014105210400016000204d4e900b743231210d6400018942130087a04aa100020ac23000688090b0cc0061a25086a40000229071085144080448a15a140200320a8006604880c38d090000750880495603200808869308a5018124804c1c2868d10e0a000000182c04412024410006580a2a42224c805421e77010015052048060a020a60c2000300998000b142002043000e489cc2080f44110b2c442a00c12042cc001a2293220020341040a89004400801264a1840469e208628a008400e010074093540008304110c4078d130026024218011448e3880306056069020042400076d01060082608ed10320028482900a828521040b12c02d7881004184c80402084e2302104a003290000004260ee40898521008272500124800240508198e1732c000280234882881282202009806045010c3039369a0006001009941a101420aa8c444c80a0cd25bc86800860000020908c0c8908150189801311911a804203000880932954010a8221084534120c01218500824806104e1441a542503201498a2550068800c00e8040228481c091c4000c00502205131074a40443848109307b80102035822a000122d1140002c0044b44b20500500c150414804241140716aaa40142404100c1c04420845ae340410040c4811a40215412023001032006f04081d20a0c07a4130380141844180c48404022894001e5040d305c0416c43a10020008040e04000016461221078600202211b8aa080935ad0190164481858020402016040a860c8044002f2820208661c012488220c3010204d0106c010090340b413500c529101308888080202e108508505201c2100b8414804ce02098069060004001801045018167f0206c81180902020402004842c29c3012d91809c052084540c2a02635051940000c02694400214221880e203441030ea6119100802402854004b0d60021521040510524032000157200000000000000000000000000000000000),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0xd208048015c400a006401100858566cc5408028243187151848404a10000821616410041208520160e8c048a4c603123103100a040000a052c6ac8260b2007200020a0f00401031008814a08c4100a6480358b81c48000020c806901062230c4044181480684805a04922804110d4c0100a0511d40230c8100200a1280e082c0070ea92e0428800428408014482054002947d080431000a461505076a2064619502100005803100842241830083228006d0610219009329000a08100add3000044095904021482030886099407020140582491008180484499000fc6040004e04020940000d005010365358804c018ce10191042a84032105a1810a88c00c230082038104e1d000519810a000088c001140c3e05008c8440f08c04d2304424151dc80680020500442020100c84cbc0004a20410059305602080817128200424e60078001438b00112602040845028690a08934a2050c7400a41801525006040011480fb50a018410046202c82808c000a088942601a1500004d0518108c4a08813c8800951000541602926001030604d2058468425800900314080e8410000118908300c48084044991cc10e400c8025011c7800a441027029a0926018508004a0300604ace800984104350010105262468404a4306102192605c673000002051114010a00000624538640012a2102240310b0400a7234005200008206bc10008940d0326008467352485400a880142158104894f8c106400802021a80128b2024103b1038401964480d50420082002a6480082000067808d40a41a825c0200a4a070601683404e6b2202841030584000420000ae02e401028501010ec080c4445a141480c100a207548204726002080318b090841002c0008b21380ac0c1004080200404e356010085782814001580801302b890d8480c230c4210048c042146006024628022248fe8183884060048004039a0010224001b60009412b22048aa700040908302550e1e220400820302524504c2001128700a043308e038420c090004510030648808a8321c0a1c63a0031204004000c02880042a8b590848000c30904d0188b0881100022e214a158068a86c80869001c820008000114000c58cc010200420018220d050650e648782cc0081129202c990a0001108803821812894600c643041682020255810006463480106814028816c1820502002064c801240c28b82a821035100b60276a30802f00090030415081000048c42002360060bb00820020417244a08ad21881c2800841c20201c00101bc021a0446000490f0c09041e0008cd6400a045321191400400089c200314411011041ab08132503320c186040000922112408002d05c2960400220054c99c2208a842083d2c3025c400c00e0a880600281a0181044406a8060147420004180018920994c18840d000509042180053080c84862619804030081124c2006aa00003c0000f2082329d124822443002188121810592200a10000120411188e7c88018812310a00180220410c334810630904002c91e7700084460e0800100030102604211c420d5204a0e910a7001049c500248a01541480001261540230412291c102080408a4029228023441d308401010c121706042210680aa4822205809101b9245448000c2114f0080200480c4a500c07088400c444084200038f030c2810150c08d882b1002084200058e010091391601158041890288880c40b388040088041316800c18ba1220000420101100f40958020e325413c064648009122002080569a042901211435191024284442003042046440213a280b0a09a21006544008884f280c200240208814604231828200aa80d124088882000160012430491c4602cc902282a092524107104948d8001882001c58220140800041142108d0054a2102a04012a44a0407b086f0102912a40102a0422950058842144100048140220d1c00208c000d894904704125248280a20499a0311c49061240034000208888124580aa8020a0c62103140882012002180a7908880115300422c828680a2e4201131021060021510a12044c561442404a102cb50082002244800931301e4152638200d481780440402100002242e8c1800b4641008801008e681180888a040c100d440344e44804038d000210820046a08d881854040a186078e0002108111180108870380529180900200807944218000915124ec04480d0222092a80b042210307424184040108654116200a24a0128810082041c4a2410620154724000094154028920051c9040072844b82900558211c421032040600040008383110800773c49a00104863040966184102200c0028462408c0089f388c44102400004280224d040c2408c2006112209245ca62082780001e00002ab0021924408060100cc323090980865000c21048500058108c194c8248c000c1000217140300ab8111040c02c0a003008a838018011d2061a5e08210a88221cc9950022001034a1d05a0008104422480001030c1826605264086ac104404411460021c8800100144c426510280135988003c104818784900031102c201ec04001c02021c50800a1c08c25a882912741020020806e830016200211890000408541060048007a00862b73036804560420aa0e8a18124009930200205020c1b408a0140b04009631300040d5202020b4106131803148a40c20e008844000284c9a02484408019a0f093385305058220c0021002040198d18001440000800209c004b0809b0a8b00dc29423a200044088688c0590486180009084d28aa10008a0180010010246002e31c281c260a88089306004510004818210e0388661028071a4400219051252060208010223c38552060840100072a890226a41480036c0012204002ce0500090030108e0c0bf8922200a312030031421018900421186218090d848ea0640080d400140a0f50804035639010020081004181a80e42608001a0041084868c60082003271020957022c0418094142d11118081b8404050a04013a03880002100010d060410a0226b390160b40307129280201d20ac12815880f3000020800932a00208021055809134c010e046e04120268a400ac2020080130418f9489040d4214008a80150925673108032605814880041eb02080002500062728010684601220422a400130e512300000a8401444502000006731d0324c204306129010b123250404005610410c800b9a903006029000850c032482ca07204112800f1c405200980038419c4c9101080918060848c40000410b808946004800d210b10d025903060400324a0341100045480089e40882918840c50590000542c2321488828001880a09a023100410c02856f809440010300525400c1280171850229648828430a05108102032440068e14000f00339210024a47408082035064d004102290001e990980402021100502000b009dc541211062590188780109880503e181440018880002840cc50005c39040e0208062180188a840c2d0426010aa1044c04398c019008d6536040500580001482010390001031f8004c910900c08044920d0140207014c8308860209420104d4811000065da8040828004a64804c204305b000a2608060c12210c04600d000042054c313022b7050543128004410085f14a001502091400810a10008a103a4bb87001a08380a4280200409862015c45028040195844100a24902d0090b00940c11011862230404b009820000091c0e8d60093280411882940880460401007828200027002683209ab1a402800010280460462460319289018b834025082410041343420800042901090c5470c6120a4081519b350d080440130028011d40090082593d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-159999) 800 928 22272 256 classes (47,32) 463 455 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160001Form1

namespace FusedCofactor160001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494108930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160001^2) : False := by
  apply PowerfulCofactorCharts.exclude 160001 494108930 401 [(-159999,800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160001Form1.verified
end FusedCofactor160001

namespace FusedCofactor160009Form3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494092460 (-159991) 2400 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 494092460 928 22272 (-159991) 2400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159991) 2400 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159991) 2400 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160009Form3

namespace FusedCofactor160009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494092460) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160009^2) : False := by
  apply PowerfulCofactorCharts.exclude 160009 494092460 401 [(-159991,2400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160009Form3.verified
end FusedCofactor160009

namespace FusedCofactor160033Form268
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494043060 (-16385) 159192 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 494043060 928 22272 (-16385) 159192 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16385) 159192 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x10180c107904890c0544295809400010108812a4d00ad164cc2043180062160800143894b84451086194004012b91411000810b54c0000818509485914008051862b0600413006249104038001540a09030485048060256a429800c0001016e8020a0822224802500814588a268491408905508364112007706284484244006405190182061b0430000481a6b24201257620041a88a09e0108345052201b00235a8088b100810f00020a4403c041098003042580351d20200f1005350608000f93130030e2c009181a101138270a0242592118a0c0885c880400464015062480400c6084802146130060c0020008a9e200025040d01100a07400480020c9a2318041b1506120e70100471390020800dc0020320140b0820810201612092080a4124c028c0043040002c880a11a1275008c00420e01462048220802214b000200151c2a080c32980310185444701208038009d85a0500601011230a472830a0070140700a8822480f9026241008081158a000a401414b07903212a9326020000038884042382098c04a0802948852011044012319000a0004900420d2168812094820520ab4011180003070b8000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16385) 159192 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160033Form268

namespace FusedCofactor160033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494043060) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160033^2) : False := by
  apply PowerfulCofactorCharts.exclude 160033 494043060 401 [(-16385,159192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160033Form268.verified
end FusedCofactor160033

namespace FusedCofactor160049Form7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 494010133 (-159951) 5600 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 494010133 928 22272 (-159951) 5600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159951) 5600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159951) 5600 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160049Form7

namespace FusedCofactor160049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 494010133) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160049^2) : False := by
  apply PowerfulCofactorCharts.exclude 160049 494010133 401 [(-159951,5600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160049Form7.verified
end FusedCofactor160049

namespace FusedCofactor160073Form157
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493960754 (-110775) 115552 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 493960754 928 22272 (-110775) 115552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-110775) 115552 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-110775) 115552 928 22272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160073Form157

namespace FusedCofactor160073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493960754) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160073^2) : False := by
  apply PowerfulCofactorCharts.exclude 160073 493960754 401 [(-110775,115552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160073Form157.verified
end FusedCofactor160073

namespace FusedCofactor160081Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493944296 (-159919) 7200 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 493944296 928 22272 (-159919) 7200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159919) 7200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4),
      (67,7,4,3,0x359c281ba27ebc653,0x80552044c0639380414844200c20420e40c48118e000223200c528022204d010d46800624920204b81028ae04944800162099440270821120290004680105a230024110240c00a4caeb0105208c644951c00029800045506418006380083308a1009c8004000c00231c60242c12e646054208c002190040083886032e57130041a742d2108221068301c808a19d046520041504181410209c4002825e051a1032a00c008208419450208a0e11b61081494c101d21a448110c1352001821619a41163800b01819300a67400c4240a68a1307a42100851d12c800a20b40200c449408048129e80340840000448a022101fa608444050182c0c4125001120122000e1125020400250a05501a0881522a1e00cd08100d624c0894800020821584580300823c9031ea0440140704c486f620e8828100a018715114000432a00103118005012d0d44914148d00844782093342c80208140a02a02c4018013020016822440401c3e0840020c00480a284c2220090a91b101000a0020a602204060c01410a249810501406a063300e80000900480d744420003c8a98c2836480451280000c0a35300308000478180802046400064a2118800421d840083031081610408e025d8109b0910c1a20544404d010c901114291c4b2412410e8d20008040010000884c49c81a24262c020046392152052022e402038aa60540d29080c1014018041094900372a81820ac0181204190284a01043dc0c02c8821010a861b91a0006cc8242040a082028c00000000000000000),
      (71,37,4,3,0x1164729716b1d977f,0x144001348ec528958202b38188220218db0010c078e01c05345a00602044705e029e2cec018c8101926410e0000a90058829d48f6484413430800a820218008be000620ba123c24910527410250da2054f0820b4850c02b00820902186840444450200220ecc9202a9b41a6f0002100243040704010322107100700a35a250800401b92a44a020062e7548202a811a0240a6040050894049043098039a6171400c422c4ce20b103283118d528400622c50e22848421400030094a600c0049080c0948f082001099400a290128248200062620f6d800ac744844ac424c208144165d028008040a81c464ab1483802045801a8081000f8404211581480d68b02681040d1144a6b18262085000400202466238191acc88240200162674042109180343110306010944000c902064986840890070f02004100012e1a21a058ac1c021b0810c123218db382a02503284845292201120e448a59000014805010b4253390cc0921260000010488aacdc04044012c010248d3420039c1c30085420c43400285020883060858b4c160a0aa051358840042202218041c900a0360c004580110e420e12402e8a28a1884f098401aa16100808226c58171838421000111562c0800a84504221101021141951260a04c4008810cc0244c82152b01412444d404c2c800050a834019140002be448004802441a242076016640e08b2133c0031a6000d20c520080900620b05a3280f1030b121064000058838005788002d3080a0a1202a004a0826800e408a200c06103445050ca420e1a892108814c02c004204c0298068180c103c00960c2d084080a00089428218043101a0820a49882302988c200004a946a900240410800800000000000000000),
      (73,35,4,3,0x1eb22c742790b8d135f,0x300803000048060ef1014820100a016a2a80a009120000b209a440e200449a23022260002080600049008416302122821060e30808002a29425004c000060083810202060e105101020880482030151301898010200d008a028412022401914100005012aa4381300120400502300a00c4a44180000c09011044010e4000241010028452206c0004217a00c0098081008502a1000120428445801080109880869001a0219026230484219000035020224003200814c20080083a14c0008841008101040008d040c620088108309e10222805930409500049c002020013104001a83490514800b10000140439044014224212004842a8506a08404004060800c20281a0108018a06002004a280110040c43011804d42060000040a04571008014200890520200a18c042004021a1320480808a04100840a410014040d2c0210da20804010f2100210a84200427840100822d84201a5810140041289080410288080902642c2010021018c2802005048802140080475112810000030215900c4061181004400a29002003028c008402c0a021800830100101082b040aa109002421221401904e101400004680090504960ac001046400202001c90005481064d00a22043c860840880a31810588001040408041088001942e080080219408026001220204600004c21090623204c202c004b0808c8400c400d110a1024000428050804080c801802f5210001b022510a00404120001384011044048180000c1129180280420500102400640e12ba40500004144c012202410a028805802040088c064540602090088204045043830202040f0803000019005214a2200080863830420a24606341080490003008000032220622c9100238112c826800024480280aa2b40280402094047b8300900006008063eb22c742790b8d135e),
      (79,28,4,3,0x130b409e755186fd2f37,0x830052083089121248106025808211860860058090ea82118243000e0290b40a04314a00400ca10228248e083502000360024902d444402e0103608c90182c00ea001284d122451008440038270190c211c40d0008809802528c8442041040568a400404a0a328100105150c0804126b0004d1129a102d48101802990110003c2a72410001c224582880c8566e0010001a08d209040412b1030a8040b0910208b48008a93088a1145024210170b000530880cc4400106440c16214044850489a30260810011a491800c109a0002881100010c408c48d846801004024a362a2602c0002482890818634e70080030022261406a4c3104000f190408180014002ac408a00304aa610903c00bc46170c18a102202001609d6440a12018109414504011b6147428820120887071004e600007002480322010090467812085220493000229100a5275222482c06530620080c88008c4400a9593620c10338004100c838021350805006042ba1242618248585038108a02018814009a238180a0290808cd90124a112010c04144848f90910318480509020564b241014002207001828260f0188244208042d9082028a1085a300040c0cd600002220104137222021a0006384405140621700032928ea04040c112c82e4ac10060014016a000408500aa04a8986322082c0684940910001004d5d4601082180820005501c90010026229480b043d0860c0048244604a40c4208007a8104466a4403401040cd0a80302509016031502500140ce828038952000a80758260041f114903088448908b588c622a041100100bb881220210345148310394c290481808c40a008ca401500150b8000125c44059bc0081c04420889c0080f0ea4008300204808840922402fe840400306248090412708820a8c040028e11286122c010986840e12400470003c2ca95c0000c70a009410626088a0c2da1210280080b822012aa358062801282507e0000210838880006c1916022009424212e2009308021e00b00648e507d2160040101c20106211421100a56001884c191000240b3c6084606200436484254021682880000000000000000000),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x220803433221388020820120180208de0c3502280008c80c80620408080f9400498285004ec108c208048058844001e028ec60006411508122927280120030710909810200b640200444401209460208441d85800002a42442924a06502000432441500220049c7640508610048a040953004208800d02233241a82008841a20495180082064282020868c21a14089c10820e0292090053b242000440a6c404690810611004150920006002a18042730020c8844005503845024a35800008502886c0198182a1665c022800050510058bd1205980100620100000055020400982709311c034aa40020a0824002c4c0c01508700644904850182261da0086201404080a120182e6411c3000220407230086020032014508a001b04008119a005044854008c08072062001486952a0200008308c049901e4010210585c4005002843a450a01800722832c08024588400804715027040482009584102001170093190a001720483112082160a17080848628420680480468242880010464c11c00802c0111164105840a21102a0302860813b1800a08d8008208200e22050a2a00005053000490b154425001a80844989046008e826404020371072510044401340b86060823014000180a110a4a000028a0591c8998c90010a006903804118820810320604bc00622072024708c4834005080000287a08020041a4099905010201088321cf28009106501020301e50640090030c410022902800d3838201040049064828fc22420018010660a22a100c6900c03406f08480422048a640eb28040ca1000a410199061a004845801004a4106d2940801006c404046040091488a0060c28681801860c0155484480412510002922708403100890d274205411c0080a44a0103b02b09241401808000060b04020018500992d508010621a4448820820880712420080443541d0049c0211a6a04302009018101a3050524023ac5221000001000d04030e29815009400a0240b908200134a841404108240111892a18708424a5008003546102078000001a128e8598000eb03201800054821a4782820000811806c08524128a82415032592204c0c422000270aa841480049406000a5028002803b2001ca4801404884800272802c10aa081a9a100201019041d284941c019400084a8604806824d4842000723801045978c57f4ec8d015ce164),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x580122022158865820004ea4700a08e103000101086e60244309c44402421054441384054000910090350a6a08254016c18442040078430d00030c0601c018dc0c0c002b482b0840c240ca004420c150248006cc80220a324090141244481189ca040a081803044c00004fb40852840240812848a0a1943102263c4000a029e81428052800400212000b0a01ad8394428803194438231140180c02115603434001170006d080403c20444203043202820d1400904a00081174880be81290e020ec22410c042610200d4421172801880008928a00582aa3c804241c8220081201240805025266624208402304a09802c19006121b00180000a01452028131e479548c02200019822110551825a80020360845139040820000a328e102a088194231404c6c8e20404c00ae20001080894050e40429500301c5c1300000001301c5e96200cec500014e29c42000084002028822a880bc100b590009568300062406012881c9ad401b000118c86200c010808a9860241122aa2010820100040742e3650141a08110c03d0009021f14810304081a0740cc3c046020022200b4640401006065c330220205340084082a084cd18420020c50a931130354102004280888840c08034241393849820a4b0e0218020460092b9082ac4a080022005208a801a1c0041b009250a281040a28524806c1001c2c00a882500220008291aa084ea480310200c2038692820c90e4e41216008181088880a100204156064464a8518200210c599082a081080165020220661d30300401013168022200203101e1981702c08106040947c2048005e01844082c1405363a1701000402084022aa24412030ca88084018023098c40006c015ac9c08a403012300060b548004d68041e808aa208a0200108000211ca39400051b980234bd1c0640000000641d1c060054a1013850148808400023a80190102389b190146214c0882a0438a628000208104e451083602000ad20c55044220cc00022018954f13c640a025140280000c006c243004c1a00c8290620108212333252050081240240802209c121009e2aa0d0028a4880008c00a74421158020432101841221b820384a40be80897440800290480145820a02610602111021e010085b0007440016160354420180c0144620e114c6008a114e0dac0286800242001000a500a140bca0280011e32204614c282890a40812010a50816f900001910600c08281029c8c40911241404812628220099b00092054182110029812181086a096a0018181d8c01c03018600058610f00102110c1b40152082b285604804480015010e411150421201111c86112033b08404000604388280712b900020d308d422022400d00000000000000000000000),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x5281000c726e902800a2048024c11220400022160549251500d3018ab04b1402100810640306148a404989208608808889208222298824153713108b408814434080503111c00e1940f4c180c0d482d043482013a021c205204e10312400243070160002c1c1b0060813203182184188928b8183819070328951841c00c310290840020ca280129080c4ac01442a10a08c401114500bb71fc241205288023dc41c02d820160014c6b20472740c42421408880a8ae1180380d6090004430806950ac0260500d2185001abec260470004f0020008396005680f14200301418403c14a1a71aa18aa052a400f0901ac112937020c247cb8c0660011686024ae00660d024085400021429624224fe101300384c0a80022c4790008849126210803604313c088e4040693110232204404806aaa842484486400893716540248506e43200002409ca40420101de540400dc280b36d2010044a6e5452c84045b2092880c05612564003624232e0180e220070084020436108ab809500803d020144f2098c0222805c1013202060011f42820420a0105a226ea28164b00580ec0088c20012a62203508028e04a08a0415488a21002a80980356a000290513a61a07118203c0882340a24e80f22600a176204164330931074f2cc1810081a22c41918620829fc012402948000308a39b0f71502210a801848f741b501608272f0000020084148325ed201182410405050214c803248a120c46020500c983884b8e0920644444cc1577204000434228095aa4929010349045808102030f42402000129a041842c187a900603004af0c1a10c102ca4000201217860204080d104960404a492ad480a2161000102775419911113024838e908e0c98050203118242892600994205050104120c4025bd2609410802000007a720834056c177890c00a84220547786ce2886000094a012401fca08230c4c11a22c08040c19a7970464866134102374280322780b92281620881e020c4702c32e4504a0002b5600c80aa00422889541028829038a0085602232a4002188801b80d0069340a2bb222d0402821020a17c4003020264041d00a22018c8279140205e00805480ea884361020108070022380c03a62123600135243501808a4826d10109a5153b291004025b6680a1d8010153dc040210129c81200002613b05092015347648801309109210aaab0090110226204464b010138881e4610360084232449088004f11a2000a8190e0064043f9221234a14200015081205833003a92030b440033018e9f121820764a441ac04878012a502a8c2ac72c2941e010c140600214780b50034e080020079000710321beac0050c2580503201a854b008611000483580e00c43a8a808881421211817271026b1940034020da01c11de2008a5024121fc76e8051444011882842a11401a918084a400a2982001084a0461801c10c548a60704c0e0c0e8a488c10c20c60264083006c1c1a000340706120012460439025021c202e402096105a0958180c197814c3801c4460500816114088168846476541208ca22208248888088308248c901289430601304080420146906a8c06580545249503422000102244192009022800a04bb27180040a50000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x187098804000189a01a24108000830876d840c0150870081a2209006001490580e015081f3a2a44300954700006004510140881180100042de0900281052a088e510812224914800400181044ed0000380383018680c8853408808f0981046a120403994640a305830050882094021980010808426985092b2b1020409a040da0881314321000a81aa02ca20004197a22a00a2347090a821401340c680240040010521462182400951001c48002030027600108d21d2221a80a00716a280c2849184028ac40010201070041a5890ce08020280416040008a648501a2ca102010012c06b0002da06834011008240090a18201041206c0202829818ca8000800540042da0a8062410a2082a000c80005019091a39004884620950309822008108010811850904d422c04080680184280022501521381c82002080c800480942aa0a867020081e11248860915c084a80c825102e00092b6006cc87504021309aa020008321a0a258818013a4b812005019010a84260245501041240400861224350226c23000c4000012b608a700302804230c644881001040118100169d8008a30605850000107200341222a4f8330484aa5204c4d71021046004603604221449090040c400b00440818052a380001210084110ec43169b4890061702c0200152025223c40a00108138481a4d10952890101f082342800c10e4840101b0209424a12a0a8c0626c3400010c108175e4c01a0a285000018948e500100b2004b005b0a06ca440c081216b806820118aa062200210018000c1b6800900689a8010b320960d0910a0001410b006111ca00044404e08c0a98b080128213c1808355002048238112030000e08a030982884c90092b838400c82260a4128322098010e0ea48049908a0c86028838000602440e2090200556080c1e420a400868ca818839011100029c443006841400028448583482668400ac8b004800b6c18000c00420022302a8c4020b00eb42408181129b0286d0069002680400538948c000050a282c0193d74084184000161b23018a82a4292148206c0401093841800a162087c04048a5484592c090e4084002811e2252025400201a0743004896cb4611b84410804240000e2a500c081100680118100484914221036031003104204759190252a9090660f92a22416002704000050d030628800dcb40040c40104004089131862100a0600728836a4000011800621b2205612243080101241040551203210a8404c0500240e92e400c08d2282c260800202ac864201057099b0036a48003a04520980a9081d44830892443c08020730a82aa148090009808200209c0e42540522000a10c00b008101a215904850c40840084080220c860548231089004e2c484c05000098002a08228412300a82da100150008000a98c0ca0a0201b024104020c2848012080440160b02da0006b01a4004020429a2c05093288001034100a0200839848d2c10070402040011a8a010c490a180a2b4700280ac2225c25884003720060200091c0045480120c23142504001001200b1816401420a84871622802a22f4c1000229a02ac0a80042614640882d8102c8102046a6a4850cb2108084000cc20148208850060d06281314ce010242b1040c878808816508980b0c060e00e00005b91040c00100094492224084538882a5040a00483da1000400c408814045100300007154806112a2e7c08540380d04940030048222c0807085401810db70860800084122c02c8c0001008c870c0000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x1209f0809a4a10124ed2808180810482497f28c220416410e402040090c0b0604022230210405842030018408e1841957f0c404260c081400822821324101000cc0012020243805200c5081408902d81929c0c04de082304092040b00c00a5888aabc03808405c802136298013c1d122580b002a241600d282480190008040042a0200035e980204204880420090588200012c0884200498056031b840138792608015684c80040928ae5160034384495020d2000a144a185080610090b3c41362322267a80052a00064194048e90cc8982f0402059c019052442040a88483071ca44162800107740a6042c4500680a1102b6ab80404b081140020510c40041842248980801100880ec40080118244080600082025115c43400024a0ac085a8000a206c92472d09020194240040820a0010cda004200911ec2095106044501471159214540988a210d683541041c0600d60004032814240054400812e10c4864dc910314288205100856080e360c018510b01090d880c40130906683e81900c28a16000100443000c741b112000e010504040e1c15e4c80008312e644700802085aaa28911762a201108f0f84041e0845d82180806024b000180010598085000088a92180844ca4230400500950bdac9308a0020260804018484050170006614809006729a3322a01400020020380083800b0c3605051880906d0840010910a008060300f14052300504c4f044170448106a6948004020010180a0424c198103002ac0121c04000005189080c8a81c0288004004020c24200250a200007041b82000d046004e7820c2194ec2288020c418a1408022224004005011018d0422014110843828a210004807eb0498840c0c108b280268c0080a00490909d4508c0ac19189a000002892d0c2144840460084112c8b3013988841c04844ac0110088c40551000204848801048d48802591400088818000524408689a20b250244314622e0121084568188523060161059d0c1011013a10428108001e402080804e019948062805485348078a02303208408d8150684c09045a582aa7010a081052843203614ca03418018c077e2088ac20141840a8800a38080921005002a0050ce2380d1a4588020c000292cc4083920100010205681d22b1b5d09001604000220e0210620e80612352080c08a8e0262134444c00004090c1030010a40b95402110848fda05740b00030015e005300800a2002b890101340c00064b04520088001400020212231810460983250000004010126330c014008c01030d8c432aca72828107812000025110084620034410d0040e408200c000c9400cac0855000000a418000820c513f0a8220b61683924222410088000698902010800004c8688a0242a0000422802c028f400880489ad3410415c10210130a5a084401c06080c122145120401a00031482a018880c91020c72284b3108285d2b900819048f80081923588c28480668a10d2c008012a2010014c414e11062000812082002204030e0100212441085e0508341e8010805000004445880804a50000005512844c0021125606100400850404c4003502807880003080920483c00090002d41a840800a6b10244040028800b9000810133204d92790450c0a09c2a28125635600402502c0952a6216c26081dc2082813200401404c011008c000848404a438830000060810408c003d0a8053a012242602019001010860100f808054296008d401150b4d2c81d46522926140421a2078005021001200a06381100204820700d880642800326900e180e171b20010c580109109040091402030c08808200804484b045120580480000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x400022200e84ae06001009303704c110298c36252015000918100016450002018452e40802e412404c500200244aa8080003a02f28141c82624c01500c4744001800120044a64085421c84008601a20a0012538921c151010412212004cc02d82118a2041c84b8000801808000194a0f207180452603000806008231121080085a528086882420980026440701b022044626000602625c710410209a502080008024240128c4a0420a9254c208004e8d2b808500a10328081000041050001a60a00488168028064e6212011048129222a00a0a09084c4aaa008ca1c830203009212004080a0832044040faa14a06008220010084d0d0061510480e2021c81810c408b71005440481849120000d22003828c43809200a110b8046006881304806a480a0c5c0013813700082400c34c408d0800027c40040082612809281014a130405a200021400118383581448099528040d12405504020810082d60726816000026c01b010402a8020e008028061089841010a593e0002d068031311085420040491a01444a88010028001a1890a1907038454500048941cec0404090002194448842090d1059446201800062028010235a1200291680804c125020210f90184808050a00c50686a48002686002041294010086810c480220088c800c0413409cca00d004704002208c3046500c5004222b3081ba500800e8280003052203855409806200408110c300009142800c2643c0060d00435102c71140c0018a2024c800405800060ac8200745008a0920481431140104a040180e061230b30520300825c866810291620040888008110404308002011211129a87e2a800c080240656430c28196000002e4020a108802484e418b011008a80518a8040854051840502900109a161834002045009166200a81049173116408114000092c404040ba870a20cc02004200254a024a00a69001ac041c21c0840041c50408888000251200478e1500302a200023a00032498d10e00281b328810c101340090080443112800142119014481d05001012959a0800093026000a22840ed10a0003512013039460404802a01c846412870488620003000883095508a5a00c810102e0c60422200229c00001040842280815343822d410210864a4004142d0208032a2420041003e302840cd00082589a02438048524120800a0850e01a2010bc84602548800048619400a8048c20681900104fc3042201014000092171c604a0109601020722201a8149290301cd800800204980d2a00914091e90048201202222901c810a014c001928298a0c0008180090100a414886204c88ae804d664040c14182040502c0431142041508641c2480006c444c10000a09c0046250c4024e90508222c304c1208418810980004988482e8486000c9082040063208a105a0a824e0050cd00008a2110818050e10086208208c00222d1417046000110042005c4419c2c5430060c15280e80b8802592401000040044901c06c3220830c8904802019000108284062900340b57490180100101d01d106258e0805800024648882110780d024ba2008001500a181a524200080d0428e0120424d00825c813084006e008200804818a418101c8620ca200d008067040f12ea0400080194140215080415428441b0d22020000a4010c04441c22086806009164019010a0404485010040ad964082b421314c06005c0194111000400ac393001508610c0d6112412000226404800084060e01002789620708c01918a4001a50c410120082e011313842160840e8022094082821110000b4104052422e1702912908c3f000a4c40020c188a1000444cc3a984008a84000011094100004683011e5c201004406046290120d20024a88000190125b88225918c41082908020198011500210407140b425844001232014182cb09014810b0080420230e0a2806e38047c2080406040000a001a80440022a56010114070632414a587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x1a100401053a030a0010407800008004835cd28227050006220352a721a5110001368404100010000404c14322a4800888081400001880b188200028940000a220804610221052003007029202d1c7260a610182009804480003851b04260001f880289090082e024208207d2484900a01329c44108100108010200c2088021a90158f16020d9124104822142a104148a009f01696340454024000144040940c808e080440028701100542700d6459e6050c378500550043261a88082064820629403a80200108120004410039080d084480090406201074084004380a406120030c40e604ee440a00c99312407152a01082013948610e1008480e88911d1068520a15204044000e4903680182c1000020848a560010802012021360008200310440400103408001921a902800022048c480287db028633094923249a006200105bcb04231180a044916101043090001c014000320400100c04418346004004870111044268508088020a00440102b0088020005718220d01800110150048c424010805c008008980060450410662008906a866044b210a09511810011204812c640805200018115e4444803e23202012842412840696428000e1a8c0557002c30840962012040009060140635001802012202d308084010a080008e20009428c10c08009a8040c020801002f1809241b8a5023300a04840c201605011ca0902014500000520616010018688cb301fb000105480112a47319a481a11e002400182828a10450164402803b7022ed020a400098c92320511b0102c51461000830001110838b4042078090001080f0b6020824221c0331794800005800830114200440920a234840020040a904100c20261311022288330080d903226360e314010101004200526341080a001d00502132200000010582501002158280c508803940054122432500e11c782170009300932b285c0180048cb0306319222a0022150509386d40042880012d0204371549182c49148000b2242287235c1d10180a160034280c045c1d6270a21226800094491a0c49547610205a40008a10015b0e48505422002a224c630606989000c01d0a6a6480648007420f1c43805261224150014e00885180a0d420040520d040000002264205005c0028084163250021004040401463836322604d80806608a220446432021804104a8100200109622824811002144060800d0000094f46601c2212082036878084000480f0210168e0844400060800431451a0406c450262498c800128205ba2076e00a011340510428a0a0c0012003c42c092cc6712a440095040006fc066988b0c0040343025000005140204829c405034021810902806620528ec12480c7a0040082018100ac800818418a148002388000828401080865a02240200c00563014030480010240234810861a00755018ac38000a134b010a41210a40202623e0091113d440c00025008131a40902440040c454828426910330ab0488023304105103000c8800801d008401211890054044000c058220c750002008806a040110028200880850b21104440709001003160c11018040010260001401c00048610404344910280c4621069ed040023002c926249486630a06df0a0091890220000a04ac24c00081604001011046002080036420240200840035289082000041a0c00b604938001101025428250b045c4488b80908043843094e40208402a547012464c98028113b9033811860024301280e10010817040230104800910858084e004110002408400200ae014a302093020808ac326100550050f6185033cd1358072150044070a00110083880981481011400012015101634b407c8028941042a142209041244d8203478d404ac2008821802040084004084111ca640280490925f020821203a0804848a008fc00032106c50e00009100c8020c043283271c5a024a070060025042204310082228000148a000208c6808c0000140808880092a261419010000400041010b640004452c272a560223000507220a59d60900080000f01040028602e504010042c000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x18001000447e31028010b0670201052200000c022800e0e85570140c00010072c442c00134691f2d00801046b012a2008888a940089013800185220e21400006842b6508084116082884a2085eb962c840134000082b0212008009121408916603008a026259940006131810082b010101101209328168a5100001003300990700c43238a1d812044200800808f2a38260080020400942811614c088a122930180411838810045511705445c048020101552a20500080868199402120c18a0a1002801060630084508a711a024424246840100040a1058104705266800080058041c00f20a0910400a65257900f802000c000410010c1411282c51031a4c00803c946d882411c80200200a26a0740081c0601412150112054702acd1020805990260803390c184582011121d8032500809a00882900242127038312a21908c80840a018c04013a0610190414808d880848ac058021d0135020090810c05e8070200cc862656000c9000012000600a6460a00828512010c86509140390362250d04402210041801e005a138000440a9048067420c429800ba19408120c06481a310d4040d100010c050809059000468760811002022162310040047000400ca5400c41ad053386024290c000222049e17120040897498ab180106ae00402001105250310800642cd5110409c041620948220022c08c08002c0b6086c0040830302b00f11120a000c80dc4a80b8200156104407145032030e2240323095e8a01464a014001620420a05cc8000908254088d0a80462268c00140e28164068a2004a600411034404283a0902804f05848a1070031434689058000a860109408190c8060e2410074700221c104420812089008085014464050c11512e26280692540215801624111a128504810800003481acc03ac208502561610006179a02500600870622c004cb08108a2281581a00001888230b4042001807c4008eb64400b8002104002cd03020002105108184020429b94141005830504450a0000361a480010b40c5000410d08a140841088ed201b08803081980442e18002ca14019d2d022a6100106c620181a00101a44014ea040408a30182e0000500003a0c0628810102b940112c04002c0c0231b0400432a205a5cc01429a000c3a1100cc08600886c025b8884108142885841000518168400092c3600002851105060d0041414eca102010c0845042000206059a001042000e801136b88011f00c0021016862088c00002c0d40a2288408699001a23070803005202cf43000434352050821ae019ac096000008409050a42c44123400d4201524b00a323a454418501311405080804882408211041c22007170041238300984c081484030a8000d048b16146007042890d07900a0482e0a1011604410032900228b01340a38140018b223100a85888152084800099d0282102340014029314028bd48626012238602605147011043540020e80a91d8098002824447806a0606081001b083681a00081881a200220948234101c81044559a13000846052504400201003ab0400c6a8c9748810024743c90222000184a12030e6505ac118015298010007100100462342202004408370b10004d048085018400045810158462c093018240814c2e800ca118217300904a8110000e42d003c00c1004220110585223604e0144853098402450a08028313280300024000049800353230998020700bd0184084802056405c200d01a890808d88094104c04302e401018c02810809884c22a460e0724212004a08802c808052600dc2444020d10c184e60083204cd00820459aa0715024405424140301c0801702b22802002009c41208db149e0080192c60451a0a441418400410001800200f804f5253280104482827801c100d0008000b325071040d042810004010b121211202c472885108063030400a0042828c18242014cc0b0808005022a554040200901d115074455100408e0c4100c064a2428881943440a148010200080320e2a7880800802110240dc28e261180704c806600400004528b40a64824044040406a08040c64300014cd2320288060334488142448008024206a080001640109a34ebd0822908a0834410808536a10b0000142382250c000e40488014a88888022a406b10400805a7c4b164001a111a7004000181407550b83800a201800002250402073068400a0463f110004000c0000000000000000000000000000),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x101290c014060001cc410040d30a020a1280904c10058002992803600020023548223280c084ab4800565050802831511a4c22041029a50010002114002028ccc64000191321144440ce08a620f010150400c8e0d8448807000423046c598c0e24c0000c030918220170303504cc41701c41050060480980100064146312828294430a0014080d10403e814202400085814382a0020234b03052e8101901098e1031140805102808800c1b13041002b801000085242d4085b6818b0e0680020410001e8072450a0084022a0036580160410da80028002d8800d286909408ec0ad406810404ca02008305085002a000001d010010a1900881e0290c2204360008112804c811482c0b084420085025084491012af204488020112084000512308a9812940c03806621000004050120291428118876a24448000a480048530e10c81c024201108a700101982c1020100742100052901b280c280190180044204100000508022cc70495b370448e1036548a28b2000a022c03b041a245110038022238100a8604640002502808b002a00102108000203764000178e18b100404601280b9981160554011720260a0039b420100128d3644a208024c800202e700781021144e6a21d20148b041010415200447112801cc02108900012724400010250c320a78c010402120214014280202000ab510221802803024409438a0080c0274007b000560400d883801ec48628006281210c4802105060098112488009883981112001401812104412c1018040121041818201244c5504001890c240283011110312c44d00c0d0092020100f0a4244c1400104411800588005c200110f210094c0c92910148600207888850c6101100462092140401d344c86903aa05000a02f61090880125200001e50020b8050408150a0a4122c0081030040c18293180004085100800a068772399890003d12240100a08011a44100094d0640466844412420065c2a450364890c004a90092088a2828a910848202e04d052c00039541ca18281404000000c006ad03c1112e2c40c40e706080880c4800406010000008401c86a26c250920064906348000404060dc0032000646294001231c0241d449162eb00c00808020190aa1e08000100048ba06a00a0228480051d0488c106180f2842b024c08200031883c8989c000184ca8245434b402301140280024325608408f1421c0880c754025163471024000308282104405305163a1a04b464b012085014c068121068501435a88215408920268109109054944c048826a200014024b423413501b086a805130480203090150101864a820958500002811540109000011066241616424201000900061182500704884415c852200162482400249032a0100a5a1c000d27190620040280024c4d11218806a4234000956223c804021902010208603b300176400850002cb53002a01545aa2808311d2008489411102818a0084500711caa7604c008801e044021a40180d21860200c1008018a08c400491580d0000954900000e140c205c1480901832c008001b00e06002c42408070838848a0004c3000081828098c8108100140a1608428030d2e860861500000110111884284008c402884402d002981012182050304509010000085a423502c12400c00ac9d7289185580e4100418b070011008a803001001063a81000145304a1015163e170200418100dd240b000043105aa07061244981094da00111001810c903212040618088501c0100a983880838340e20c106a22a6804002100180810515018444a49106400118208824400045514ab08c1004034088a6009046a85310689146200c03c00c7422811003000c00391004c006c099200200831956a9054020d00023c544160044127014a200a8a9202e0b1a12080602c9800002078805e61018800208c000080a7590904841000218828c40a48842085f0822108f1827a589080001404a812361c4890129a0924308428001418114482c122890100093820d8600be0d0c4c12008610600426a440c688448c665d0004c5040c9e002001826197142035800080005411110017844014a2668815240485c033202528820244040c60335855a012101247404781820501008541e42280062c20042f70086540400b0d60e020b28020880208240100a0970c01e4310610849a2c02402202880c10800a407924000000a180a12209c00515082028008c5061020ea5a000321c2482027c14178000430017110124101b484766700822c00020a14404811b01504491108907600402200020320082010404dc4a89442b4207841a050846008128352168086904248780120160140005784e03006e846a00468340a04a0824000c0e910002848c942c97288000203c010d0cc4006200985a00264a43c85a090110140c818c80200ac102524113c0ac89800425d8190221511a4400914c88e140c00288a171605901d09000c928008808f02e204e30422d841468820c1490908200009002028104f30149245800b2408c01188039960130020c00202802000688547295041c460c0842191188860c90c28041c6021c06430c9008e004a02860200808940028c14c68c8000a281300a26304518848500c020ab0206b1407528168262000705a01a482224020520c9a009910001004104811840681601850080000083b1c8844a0b0319108a018a49020802000180084f11c04619501308010258f06080300820610808009ca9214886130000158230812012012c4840b58a5c5010cc80548410620cb200a804104128870ec4a080000000000000000000000000000000),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x8814801011940a0fa210001800210122181119200b3ddc000ac8a14056222010a0a20680105040326904405000c0300320414081408a0490b00100082802045a888028a80080102188522dd008a8200204031b2093141300320310e12010070d08ba14030040806085061480301004430803a07b48c608da80dac099841421000206042020800c89406c302c00021022443020b01482000224910801308db2b84be0a62024a06102200426cb700000c222004080062181840106a00011050c82280288181010068a90a4c00520308262884004000360122a2c08f04040d15405491c492014008408ab8030a220804006320930801008100a0c101020802922c202185ac00200040f180a090702120260925750968e030900160d80c012605899c011e4083c8f0260310e740c964032002641714099112000400241c504450d03008800680041c0c01540020819034002c60180200006cca054305b362804c10ca015888006ba00d00454030a0828b1c000f9a437aa085020851004b329d4432024014a900b12261218c220402002009304089a04c1803100460b610b5408804891831082c0c6a984211200842412a006a100141226402022010c0434106088022118460080801402aa031112ac052c1050110ab8c912149148204ab502883cc031008a49280488211a12a90090499100034af84e070b402805b2c108204895d90d581007000994ae1908c020000b804622e12214c82581000808800014043052000926000720c6700000130025005426500108082027110002025880600a414e00a081200003a808c0020c81120222aca2a18520ba11540082c280811ca008228424c0d010000140880e3004600e312208108003084c20021ca0110020c063100c204e12b26b00c407c2442a40424423d84000101214001820c8580190c8003dc580a04014b80183a8c0aa60820610260081000182a20980c00134b0500814104c064d0210010100802019008a5c80084025062040c440270028822920040002d220140c00a100401509001a41224082510d00200f441900801a08cc8007909dbd420600158001068e190a4400512200500000001182c120a10000a20092851d40e012580318a630152400d8306463e400a082034c524146498856120842be000303c09000284c108048802051054001c1c1084a1412840940002024010886a0484101480601c960340010e89027d1b809b264000a80010a0314003c1ac01084c042240001543728042c8e94210281050504a1611508c7e4204190058846c844944442626004050482000410080009254009590fa08008202041828408440002d4910098ec000200200728801208080548016d014119004a040084a308000910504031302a09110128440c9820210dc240010840908040080000786104000000413a0b4290083b0104206292426408014108000350000c581100404180d440c050102005e6080082800e11600098121e378f0090488b8f0010080102859134a10f9d9324a49000402e202008528460239bd00633480404876d102556cc39e200008901072c902b040a802914462810180224921166128340f12e648c882109e0201c15c08604408931c6446100588640044622b01b008e233455c0830108019221209661182034c6c1a989a9022700024319813142084180020100002d0108c8c80006240050810091401a02e120110882086394e814a00135065d90028120445808004c41021a48182402204102291d8113882b894c5850802300604525210c0610a08c8e029113cc0180716c0a8200c480100080608040a3a0100882b41a03410420284000a042821008e0c0940900a8420481740501855a429206264f80e008614a1819352cc141649882210112084044009c509010220ee0822003024000801d016604c00c88ee294208b1ba90001268d0b8242015748032b102984049031423801418a88e405141c590a36011188840583a120227168448905103f0211890088293ca01050004084000a0111b02881ca898c10021087046a2109e463c2080439403b0121001109f0010408080102800020a10445e5814686884019ac40547404148203071a49402317a74030b480050480081048214880a860400480d45480604102ad0c3a80094020fb4205102a0a184ae3098a0928406806258c12d1201102b4069004a81da2184226e220d21d40a180000dd410dac85020c10640906731100d204400804004289a201a01c004c02890824011040094225406008108408e40122844400604044816820854c6c0e00100600013c44024040009000065c0e40012002620230001821d606a034c2664043222073c02b471a170022508029415e109030cc20411000021410460184cc0e58008128011303a2250202b4848002ca91827121419000a000c4d80100881805828522407020090a0c0400030402d8084904708402300414d04210000848480380500044106a2a0892f17907003116120080844130806f080e09810eb8c240a88828e2849128214c202c500001121a420a1200c0118a20008148147802130c0c14200804004002c82080029280a40820005001a86024019232144f1408044514240852340611e5f08078c25064d0216583c11402048050b00708f80110842852020400300029400093202179190914140c2d4242881450803c4c48a8c1c022816b001121410c204bc521610f815034106ac201812007024a03593910060508400108008c80800466a6c8080d6430154281148046302d0d189086304081c489a612004c0400990084001120100244400100346e82b04b4e3d88982010c458694000380112810000265002424422b3c7b5204128090220c9161405200031088020151d1d494e220043250981828d8f44802308a08092c906610494105350555c086400310d010001a0000411200c0cb02a8035c056c240410038c0803f405515d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,3,2,0x1a74fc92abc21827733b90610f5524fcb97,0xd9040c06c0020d00a120d324c98221801214d2402c8296082d34a0020300b4400093440010210102a440431086831ca02042c108661441060003941023984d00100134c3c0801406400803801451a8316100401d14868480200a600380e8224003110c0628048408244e4d0213043481081009ccd04452001207a5a04c2c80400580000083d86c02e8980890430119183a1843300218502042a60890a22046808f048000180001f880886400420a28405205513203821438454f022087120c1000038080912d000a0370001d3004042884290c4d00064404028c029081244400902104841524bc68298049480c8344110280103782c43840d1411a09a00302403808e100055104512006bca11e3800062a20aa825a88850449601040108228213a4850b058029290400601e008c052405803730a01184ca82241105c12644221a898260a0000101040b101010004afb0201035600e180062409004076092820a70801000990501220006a102118912a4080cc92a84464241601002c72486009280828e842180900010508768c100142240028a80015000b88290409b502c61302c96200840228012225510200c0804091012242910423484344082080d14400480770400807406a15042102101280e200230e00108608c30042864438c1954958882420030494040200406854001a980c8c0891080a24021e75001168403580402b12000440014c00a986022e388a4220804400a32bd224080aa06e44040040e42630200e1669008480304804a4418068001502080911910018471121230064086a61865088000080a6081280c300810c22949800d088511402478000992491048a400028f8280770140021108013c94a02c21a90b1053009e020a4858061611b22121a4024a402654004170100f10c0350240016033468184670080222ae2804204009142c88a40006a00a004080820014060431280181309132686940000270b8420104080040025e58018c110831494496580084428883110300004081108812000282d3182622108485a184249118e092470011d2801d018040444002d8600080002602a211c0741a41025800010419008905020115002806cb3501000809581049040322545101488c0000066a121062080091006a42d0c08709611c428462880208430083059444203340500c342031c98c581020060604c09012040800051051a4109184b10001c021288240812c84800610304211068ca0020480900b028040128d6e89704000088440e22008c90080745c00600801082254044109c238027820b1808200e08402840001781000803214a1d0802a06810a5889835901042200102268100004487646424a60046501018010e210888014004b264a004280021040a93948029403295ca0a10029d101894001090ca6018001389a40009005727d0840414d8928710058220d300418668060a4102022a06a4202208461600201118580006e930415e1880084a301826280201b20208190149115449012e08120a13910205141a9ac10432506aa022005501048221309037084d05b0400a3004100089c0061020044880342148a0441028608d264200e0080010404a5840600a225a04a54a48c1206101540430241892952902d222803010d29010400080380213258830a04110289421600891002043001c880041006280106d059087604864220904055002202ab05261041acac14502044e42824083a4049154449404c082026c0200a320c062908008c3d41064bb0000d0c440200343108220212b02a20204128300b30c100658220d00470a48d94101085f27500480012c8e4000c0329848400148c045ca0042829d4a6014a0094e4a81042000a1002932690014008884238400c04053100329213137091000040b2204002210404d60c88d2840b02a0085c294260080040f400010a01083802080c6820f200e21c84110152208400803001d1700804988022381108800010748bb58a40100a068048090200298b0442106043000909a4081208a4201c0004690c48412c5045000081024048190303002040d18c9c6021618050166021114d0608061082008a310a11c4348708185a12b004480082304242b300000188940451522601049040d480800405669b00a005440205048804c1040000d20412c1701c422a032000080030da001110100c05c00a5c4007124838c449210c2d0908422320c65a0a0002408844081000060446088a110800d34914946084418c00d3d200100081040210e872000014b0b26448640c00a4610301400208081002802b00012889a14480102100a3aa2200807310c0b166034001205601847804074100153201292012c24226c434300d0928203c806504684ac21a02949e4008442001407700a0f8a0001289044924c8000f12014450885800c94a21840806180a40832808000088530c32b081300624244710c0044c448082054000b00c1129009060090804b343802063213810010113b02a8081225ea628011008221288e3a2030ca801940011000246a0100d6010b4400573c20122808448818980cac00150b010020101490600212088d4954c18e1130a10061883084003862002380a404204210542b01700801077009001145808208116109621044a12240448100818020455222400a2010802349a06431a056c8104a08e80054000a8a001221400418b708504000480c210b8a080a480309271a0040341213110aa49980812a448c42042b0002240504c800400872820a4837010048123000c380356040206fa9000404046810404000028320c8ac22113241d0441220a990c402867600d0125018803c0300104a4a00d0685092e420a208401040349105088ad20aa822a30000e3c429eb002451045500043880e01206002c82c4145810e11a0f60400a044116098094900ca0b1e9254109042048011124084a018a01011300059184a108a1010065c00076028005a448080e00004182470822079510e1420e026455025010a2821001308808fc0000c0000907880b10222848832a102050c2006610c2e0c4c406104880c8ba01b0de0800000d001009a1902d2f0240025110599c8040840961064205939120810900a3018446001220b80e00328020090b0945c010043460ac51400e0080130140081e196400400590ce20414e000304114330841a102029c60b084610112a040420400116480011680602002965a0834a09a0125942400c220c99265824280582001b018104d80000000000000000000000000000000000),
      (139,84,3,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x2140390104004000c136d2000320e85430001440022980ad86280870909856421808249856b8d0018084400434022002051b1818200780441672460480613120100220089040208668080102740100404002f7830d021200a0244008a01a89c182006a08081454504881205849c4090d0005002a41021420128820aa4020145e0818e28c0000ca05480b040012410429c4b0480d21190158040002098500111a2400997c0021400068902438ec4350e0041903b0002084944081708004802812050011ec2410321b2141b340811032000322c022210062810480000b211c0d980280c18140821008e0265108d24041e4006912474098105188061040194d200802d5c90000818c428886085591048a400210a01c0020c020050208d0a006de10795008008ae00283400a621a18c8204a214050010408fa051041705002c01040354041915d040228a18620222201048221000e31a8918102004065d0cc42c780005070a0088084a090c0d0902a2046400473129200444028805690e581400305084884252302408c0a02ec1418242221000c42080941202000a92c7840782088c0840182140200084058004814a6205b4392108d2c880f0000b01b0262121a082048980414a810128c8101308840000a514d6a40b018018a8504a020100b00c04058b582021400144422a0120900050c089230a5024c802a2802000120c44f1641405043060104088540080090018c283d810083294800046a1c074200c1c020e5a98b010018020220894428244b828841220bd4541102440ca0c0104000745c04005207121038d000c00104cc00444001a3444d00684281002203010244c0584c0c00e88004900d48940002900c0614620211040020912176010069444061264812039c600c024041016602008845c8404200a01084a40320420ae00201a31138c210e50100a05010060428008a32809aaa9761402140088001ca8480208368804448488205129401c800d21202442900021058864e00280984a1a021001046b00206c1801a03041e1a44811610588c0d910420020040100806174c00213002201004001a63a26160804811d0894c03f40018209103800012092c002114440742032124084005028820915d600014110a4c90412804a4101086604608c41c001198c58022a03000830000c04a200b4908e80a11a4255100202108840184b05841e414188042922b210f14009404251003005109000462a110010221ab102a08404500c3020580024208a14ef01201280009a04000e502ce10c28031011c0904002270023480b328082000a184409810400ac30a4194a200241d000423b600205108440c987206002900ac038053608c2062000c1084c6158202020404808084ca00821188219151203c6284510a20404624080006601a2a70888988a19000cc2890009f523c242067249b4020801000c010002000764e80601802c1e820306c18a4010813e001b424816443a028c21220042802840058d1000902100210c2a2160080d0150d40080702c800514827308090808901c2018500087151824b09240a40020212218b0040040c12018190b26102c10407000220a210a4191e02210e1002800424dc0000140234904558000c8281064e4a2604141000880bc284e21006d2020914301039404d0800003010c02841c00189881424088154400372960a03004103d282413000001280151033d0a8080861109c0608822a270708110021a00c39101315640042c108928406420d4430304211044509247426003081402484c22e200381cc07066590d40848001d0014a000403150288010040210975204821614046e8480a38007b5488e42140500008324882804800031e9204439201520000504d502002000c418325181d4121034004b00280200620006604441804e000548414821408500264020322d980000838608412208c4684830909102800b00225682828020818e0825251000c52434022108004800e63881b20446050280052830004330411082b060018f9060591902420429c102098a26962463088100044413009280112800040e411b212d222010854100114500a1c482000801d408a40c34491e0c01238e812c8002b208796290480020200414851820b80628a200480a1982600582001004818008a1a4d521280a840082c260545a010002c080c10811ae000600ea129c2088810000e0215c00a290584209a000524d42c502081848034841b04230068e9804099003c0800c029901c6213341041b888020047a400410022041a64b8161da32000090d81002424000102a62c0c00601d04e1006454a200500884421d02390028020855896409014948122100224d121998a0d268166024000038046a20a010240400c102100a060c0c8e0284a410208100020260271280007a600705284db11e00890890800164022a33021f102100182e9120120a2240004020a20c1023a46a564320048ae9485024520405066000231480c9a80014205501061031c0bc0230440c8099c50000acc81940400c0013220aa40201eb0b28080182b11084010000624849144122109051112a4005884240c4010160d808600186028963821230382002010804ac2340d00100120d2a2268d011081000d268231f0102c01a620125090d10805a0b05d405000a01870608a5404020ba042040219228580342246b1282a0044021900050301802434500810890004e0f28003a06048688014404140940304310142200230132c9924204005e2550041482900306014d5032828a112204928002064801812403842b4024100450103c2c488400082014540812f2010800256219341460c94080608890504002a19004281180c02029fd1ad06080030c0cf0101000221180308050508a000842580088e8002c48820b4a08418014410170440b2210030e120082280500101608880042082a408191161823b8605288400d732110882c00010444680c80e1400880008c120086e0242498cb6a84000008934010c02301d043007188841002604105424c8a8c300c56501080110851006026115260667022044840080189a40004c00a04013181600098a00828c693800a8115a0a8120081172c02900aa2e880450520402400000f400002c254cac096182418c08091080c2043080d010495851003010082578200a40860300940a34090111482c8985a08100c480a010b02ca027000801140d4c51122d06107621600206502c000a921080c03d0215060c40d005b44c020f2640e08020903b0080000044e0915c3402309bb000804c1000a00014280222108a80182900010548229b2860244885124697168000010b91180260400b030ab7730c190a4be0af82daf67cf3112af2),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x3260241000608c80cd00c00a83815969221003a800010ac405004a17110d701000358020030300012126200051085324840089608ba124a020246a9520668200a81690520000f910880800100670392412522c50860003012590a00950402001dd410b60004300400449492941c05c11069020a10122aaa802cc924020808110a58219044d0625202a19010111020800c180040e2cc4804006a4da40b203500140d0220c4001194301f13f8b888000c018a40000c020040003134401420000908018869062102214468e466241a211845201021222030808600e0030c216094a00510e1c20681942102000ac540422012a8001000c306003b0864a144903000c8820530c80a006482396802041045000e400c9219228220003273a902984a04103c416040400c2c0c004511c8a400989360038141032016002011608c22208a30385813028483e1000a0602102050131a00000090210be98ad61111280004808703200b02a0170080282084c00c45380a8246d0848062201300895402220801145088d046210720211416004c458a205e0114884063040a804c2b0102a60b120507008414000a24040ac8540204a0201a0ac08802221000144706f6140d82081421802b0305180c000002ea015569b0284048c6c4010005007609f801c20b3d000040802008089001429222520478c1808e410b128020011421900d42580f081828680a0b604001240808423404206085018c28e01a0d1060881027290640a010030a6c4009024244949c1094051806e001a890983028242838811004150e002c4284580630001c080c01468c0180266000e0270304aa340ec0001071c4810208124449826040102026098300601450402e011290660890a417009322001042009a0b0614416930060164c030d408a6884a00901004080992180224434ac0974040082052c9b80001404c909068500082e00008467122819808a10b806026a00844a10211079c14524280100c84a3e448092000190020014d0018020444440004004cc576400240ef509400464800c0900b024d200826c3084c64004087e042860254bc016804ca100a00023004442402041c14194200098ea200c2001051414b160806b120092224160002e9022900209a18008ec45804404a8098c031055400918001005462003404024c209258423822a149100201684e0c086a50436a081043020a01c10115a05380000441e200402b0400b548020e200d1520420a95050120880242415cc06382a01212a82021200217104210000156a4310200b111211842318620402084000e488805090343385430856008004a41002088280404018f01b0e4703814448008030d540a24220504082029010230aa2e0b2215240000860521430180e002a29448a04bc22c8002c420115803243404d22012a2004821203010201409a81880020b54228844a2082d50010c00413061e9810200a29202040c11a105884440514410919c3220880aa0840b15800200845422100a66f0900804260b2400062340a0002092d868000220020d710430e00000e00174c0cca280200518104a0a521c8490248100aa00c84080800004000b0120c224b0114c6f0c611c5012449003404050ca1240ec4909086845004001191822980064b2590c442254c04040940202483368100c2400070483a481b008002863002c21000c020c09640808646024691058142814268114084a2b41c01800050342465502024088149c002c10844c83d8034260040038992201301846400c25230f2804601301080206420580010a851810204810002543142cf44028354060e0894081210330240240829940180520c210004191f90042108048a040400b4f0000805f492a0008c06a2c888e080400860129540415c004020818301031258024410a0207062de104141043da30702028411200d24604060c08201001d410154a403080100838889a2b0188002a497d008000796801010289008421004fc4c100042182500c014ca0812012066042408148838301560a01179a14615200040902040c50a84000d021302008406403100a7862521801310c0640224c8e00100321600de09910841a001c94088120205531216050000c01c16a29081440b2140a140d044b1203130808134818201800421a00630a000806c092e09070001218040b6609202014810101952211184d2693000ca20c4c400100510b0848491b81242985010160049124051c43187b194406922182406800100000808109802a80409204909c252829040c500200a2998197400380000386104758200220000b0da48200028162300012683210080487b32804221510802000d4681082a80882261cc4841145011108d042c418102024a2802040cbc30641001840055a08229108a2156820008c0ac8140204060242090022a40225901612600d440211a0009a21e9028914a2a00380c0614250308000125422683a2a8620404a02081050221228155860080091140e071386c078c010100a08820041290008035086150e61604850088938001082010230c6210c42444680204612b5400004210474200242020aa42402a0e3019d4121200882405054a821025458023820095680106a010023c1100000e502d44041c028206104082b61052b0818390b4020044942a20e210d248219201016002315004000c480155046018c80a901100d11b8800c2c82004a204ba000341222480246b008346941450400218022b8c800214c141c1020121110062000280429900b401e952030a103f0810013190861b2080259206804818009310014857b812001375199001000111110200c00594002004c0002480913e290980400a125141cf0442042910802b20300e842880cc0a24731080003a080050b0484990140000ec9a5020801017481a96112200c24c808100404802908b288158601934030064b411430682c80210400226480741284883304a4403a010514030060c8320204010320c9112408204091c7040001b8162a9060720380033200c018b14018081c0006300d10a11a0038541004408e0a120a060c848ac003b00c5014841c9491212048011b2860040281304a7204088304582c038a18c050830210162108081240010368280b0a0c08780d215804c214400200a468413880c18f10252224a14004880802008100005e6821c00fc8370050004011b189010a06cb55402ba00000180c50606a00c2140820d81437b07114000422200881a82c020290201509a8101228001410807050246832a0406a1900a81063010894403d0228d11900341442027042310588851440082220154880640223009085b120a80e51180190820a00807402a0680260708090000a444435a8cbe842048000002c640502042030280043e090a0640d0e0628822218834402003402604140e003648c801289c45100181a18010103411e0410290ca04ae726000220a24c2498013800510410200b4e209300280986502089800604914293086e0030618004000aa402210151a800204214c0b021c3845002948342186003803080860222420402510c422c1233138b11422042304b08c008480002140116460001002018000128c01800088e8fe47c0614c40011822058140056026812d92b00100919a381000c18008204440404c2a02523059104c20d284408082012499a00aaaa240428204b0441d01c14a494910010061000368415dc0020105480284d240600030851a2524124e073004000808844f80002504b40a8020b30254ab1202029242e8834880109265084500023242400060600200d600040758447429005011a840000ae004224b4d40e0a8018059809883000412032600000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-159919) 7200 928 22272 256 classes (39,32) 463 455 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160081Form9

namespace FusedCofactor160081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493944296) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160081^2) : False := by
  apply PowerfulCofactorCharts.exclude 160081 493944296 401 [(-159919,7200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160081Form9.verified
end FusedCofactor160081

namespace FusedCofactor160169Form13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493763358 (-159831) 10400 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 493763358 926 22224 (-159831) 10400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159831) 10400 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4),
      (67,7,4,3,0x359c281ba27ebc653,0x1454260082409d680004204da100180d01e12848028d005400130f826121010480540841a20494028021e1429012611193011700840da0001080694008228b0880d402283aa00c2540a1304081102f1c02c00d21404000a802989c105b16c04100101080c2220038544081620442555481a8348008248054c098b04c020600f10880115b1282431094018011a742603048210291112140b88a10232c8400582c80c0508021000e270036d268111004068d80651c012011a05221509b070000d340182241014802d41ac8e50431451602021202910b831086a20220c0b900014200c159310000880ab0e002940e20100460487c881006206c2006821c0032048243021609038600848000b08c60f08023b0ca1214013010440005250614a08048c2129f6202005240621198161490f0408141392002c908009121084f41080cd0084111193384080010a28e8d60098a013100d4a2000c042431550049a052000080380108034512145322040483c48006022046402a080b08814020d0008006121f4b50976c001038804010310841013a11402421428204cc54226020800008c9980a4594c0442628400809126098a014080a08420cf140090240001562e427062008511407061002924e0312040c08108561410da18b008404588100620c0806090831541024a630050c2057401609049c402000c10fe0440000632044122d4906138051820d8502045369000e0100030240a060d1552443004008a72e091121901100d08118411a0880000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159831) 10400 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160169Form13

namespace FusedCofactor160169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493763358) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160169^2) : False := by
  apply PowerfulCofactorCharts.exclude 160169 493763358 401 [(-159831,10400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160169Form13.verified
end FusedCofactor160169

namespace FusedCofactor160201Form235
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493697603 (-49751) 152280 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 493697603 926 22224 (-49751) 152280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49751) 152280 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49751) 152280 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160201Form235

namespace FusedCofactor160201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493697603) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160201^2) : False := by
  apply PowerfulCofactorCharts.exclude 160201 493697603 401 [(-49751,152280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160201Form235.verified
end FusedCofactor160201

namespace FusedCofactor160217Form196
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493664734 (-83385) 136808 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 493664734 926 22224 (-83385) 136808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-83385) 136808 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-83385) 136808 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160217Form196

namespace FusedCofactor160217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493664734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160217^2) : False := by
  apply PowerfulCofactorCharts.exclude 160217 493664734 401 [(-83385,136808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160217Form196.verified
end FusedCofactor160217

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table160001 : choices 20000 32 [160001,160009,160033,160049,160073,160081,160169,160201,160217] #[0,0,3,5,0,3,0,23,3,0,0,3,7,5,3,13,47,3,5,7,3,0,31,3,11,0,3,0,5,3,23,191] := by unfold choices; decide +kernel
theorem exclude160001to160257 {b k x y : ℕ} (lo : 160001≤k) (hi : k<160257) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table160001 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor160001.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160001^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494108931^3*160001^2).trans z)) limit
  · apply FusedCofactor160009.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160009^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494092461^3*160009^2).trans z)) limit
  · apply FusedCofactor160033.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160033^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494043061^3*160033^2).trans z)) limit
  · apply FusedCofactor160049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤494010134^3*160049^2).trans z)) limit
  · apply FusedCofactor160073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493960755^3*160073^2).trans z)) limit
  · apply FusedCofactor160081.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160081^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493944297^3*160081^2).trans z)) limit
  · apply FusedCofactor160169.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160169^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493763359^3*160169^2).trans z)) limit
  · apply FusedCofactor160201.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160201^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493697604^3*160201^2).trans z)) limit
  · apply FusedCofactor160217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493664735^3*160217^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor160289Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493516891 (-159711) 13600 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 493516891 926 22224 (-159711) 13600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159711) 13600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159711) 13600 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160289Form17

namespace FusedCofactor160289Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493516891 (-109089) 117440 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 493516891 926 22224 (-109089) 117440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-109089) 117440 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-109089) 117440 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160289Form160

namespace FusedCofactor160289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493516891) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160289^2) : False := by
  apply PowerfulCofactorCharts.exclude 160289 493516891 401 [(-159711,13600),(-109089,117440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor160289Form17.verified
  · exact FusedCofactor160289Form160.verified
end FusedCofactor160289

namespace FusedCofactor160313Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493467634 (-154905) 41288 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 493467634 926 22224 (-154905) 41288 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-154905) 41288 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x14080001f48714ec065914008148101052400f348b21974542420432206e111440429ce68940c300c8041701013540ca342818a1802804091a014148108256780cce070084000b04a08333022800008c0e046b04604107209e010051121a00a284620060148110500930330851c0d70131c1080761a72161114090b80e74053274000942002026b94405a22078062d2045600f47a110d4c58e200478d851412209448801158436190000220000518a00d142a1b8101a8d120c10308f468c5a04c2b08b50b6b0001443609925a58102b63c003e1260085908200038484242250202040d23001042024c04121298909900009a00813081c0868400102a0d0182b44701307644a229080cd200a8442c081414025040819008aa028008018860029c3d0440200050260511ac2868100ae40064448408830562012200448a02421180912224001404c94a01199432c3163480868b8448434002b601600041280158b01366630809a1b83a18842100a800300e582ca1048193813510040828650c20294a00838c192292e4c300430090081003101873050800020142411c821218a82202a04823bc10401204300d68000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-154905) 41288 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160313Form52

namespace FusedCofactor160313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493467634) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160313^2) : False := by
  apply PowerfulCofactorCharts.exclude 160313 493467634 401 [(-154905,41288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160313Form52.verified
end FusedCofactor160313

namespace FusedCofactor160361Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493369158 (-159639) 15200 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 493369158 926 22224 (-159639) 15200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159639) 15200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159639) 15200 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160361Form19

namespace FusedCofactor160361Form205
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493369158 (-76311) 141040 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 493369158 926 22224 (-76311) 141040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-76311) 141040 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x1091209e0830180c000a406a508a803500b25481108091800630810cc9a21d291c28001068600800a618422882d08100088289d584a4286040000c80d4618a0100289c822491803208010c090502a8001c0095a9018048284a17680800030019290049111041410092164511a281012209b042a82440a2421221460ee005810602628098005658120000c20d9608011ba92010920a2c108079051144056b100360112d04000f081008d03000642080f008900404b8ac01a427c0004182b2802389003470c00c8c901439072202160611030518849a4242a00988008044e0121063002012461000c1803218a1020a4000479510004800b81402202c582018c459304018802039c12182a2003b00104009c8a04104340a013012501049048680400830800c500c920e485885011340058a01c10800c4020d2844010441204c04150e2a001000222a1808c0194c686e40070041203d0c488080600a0480a03801430538a409f0124411500c146a2040402091409e0d28280250100001019325521119041c4202111c412844a50041480500098c480220885a12c1080248000d504a041290481474383000062200000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-76311) 141040 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160361Form205

namespace FusedCofactor160361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493369158) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160361^2) : False := by
  apply PowerfulCofactorCharts.exclude 160361 493369158 401 [(-159639,15200),(-76311,141040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor160361Form19.verified
  · exact FusedCofactor160361Form205.verified
end FusedCofactor160361

namespace FusedCofactor160409Form200
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493270731 (-80409) 138800 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 493270731 926 22224 (-80409) 138800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-80409) 138800 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-80409) 138800 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160409Form200

namespace FusedCofactor160409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493270731) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160409^2) : False := by
  apply PowerfulCofactorCharts.exclude 160409 493270731 401 [(-80409,138800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160409Form200.verified
end FusedCofactor160409

namespace FusedCofactor160441Form21
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493205140 (-159559) 16800 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 493205140 926 22224 (-159559) 16800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159559) 16800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159559) 16800 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160441Form21

namespace FusedCofactor160441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493205140) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160441^2) : False := by
  apply PowerfulCofactorCharts.exclude 160441 493205140 401 [(-159559,16800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160441Form21.verified
end FusedCofactor160441

namespace FusedCofactor160481Form241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 493123182 (-44319) 154240 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 493123182 926 22224 (-44319) 154240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-44319) 154240 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-44319) 154240 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160481Form241

namespace FusedCofactor160481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 493123182) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160481^2) : False := by
  apply PowerfulCofactorCharts.exclude 160481 493123182 401 [(-44319,154240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160481Form241.verified
end FusedCofactor160481

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table160257 : choices 20032 32 [160289,160313,160361,160409,160441,160481] #[3,5,83,3,0,157,3,0,7,3,223,5,3,0,11,3,5,107,3,0,19,3,7,0,3,11,5,3,0,7,3,5] := by unfold choices; decide +kernel
theorem exclude160257to160513 {b k x y : ℕ} (lo : 160257≤k) (hi : k<160513) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table160257 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor160289.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160289^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493516892^3*160289^2).trans z)) limit
  · apply FusedCofactor160313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493467635^3*160313^2).trans z)) limit
  · apply FusedCofactor160361.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160361^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493369159^3*160361^2).trans z)) limit
  · apply FusedCofactor160409.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160409^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493270732^3*160409^2).trans z)) limit
  · apply FusedCofactor160441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493205141^3*160441^2).trans z)) limit
  · apply FusedCofactor160481.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160481^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤493123183^3*160481^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor160553Form83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492975744 (-146775) 65072 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 492975744 926 22224 (-146775) 65072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-146775) 65072 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-146775) 65072 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160553Form83

namespace FusedCofactor160553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492975744) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160553^2) : False := by
  apply PowerfulCofactorCharts.exclude 160553 492975744 401 [(-146775,65072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160553Form83.verified
end FusedCofactor160553

namespace FusedCofactor160649Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492779330 (-151401) 53720 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 492779330 926 22224 (-151401) 53720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-151401) 53720 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-151401) 53720 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160649Form68

namespace FusedCofactor160649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492779330) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160649^2) : False := by
  apply PowerfulCofactorCharts.exclude 160649 492779330 401 [(-151401,53720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160649Form68.verified
end FusedCofactor160649

namespace FusedCofactor160681Form115
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492713903 (-134231) 88320 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 492713903 926 22224 (-134231) 88320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-134231) 88320 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-134231) 88320 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160681Form115

namespace FusedCofactor160681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492713903) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160681^2) : False := by
  apply PowerfulCofactorCharts.exclude 160681 492713903 401 [(-134231,88320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160681Form115.verified
end FusedCofactor160681

namespace FusedCofactor160697Form139
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492681197 (-122055) 104528 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 492681197 926 22224 (-122055) 104528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-122055) 104528 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-122055) 104528 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160697Form139

namespace FusedCofactor160697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492681197) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160697^2) : False := by
  apply PowerfulCofactorCharts.exclude 160697 492681197 401 [(-122055,104528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160697Form139.verified
end FusedCofactor160697

namespace FusedCofactor160729Form27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492615802 (-159271) 21600 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 492615802 926 22224 (-159271) 21600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159271) 21600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159271) 21600 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160729Form27

namespace FusedCofactor160729Form248
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492615802 (-37721) 156240 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 492615802 926 22224 (-37721) 156240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37721) 156240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-37721) 156240 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160729Form248

namespace FusedCofactor160729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492615802) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160729^2) : False := by
  apply PowerfulCofactorCharts.exclude 160729 492615802 401 [(-159271,21600),(-37721,156240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor160729Form27.verified
  · exact FusedCofactor160729Form248.verified
end FusedCofactor160729

namespace FusedCofactor160753Form232
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492566770 (-53105) 151728 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 492566770 926 22224 (-53105) 151728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-53105) 151728 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-53105) 151728 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160753Form232

namespace FusedCofactor160753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492566770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160753^2) : False := by
  apply PowerfulCofactorCharts.exclude 160753 492566770 401 [(-53105,151728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160753Form232.verified
end FusedCofactor160753

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table160513 : choices 20064 32 [160553,160649,160681,160697,160729,160753] #[151,3,229,13,3,0,307,3,103,5,3,7,23,3,5,11,3,0,7,3,31,0,3,0,5,3,11,0,3,5,0,3] := by unfold choices; decide +kernel
theorem exclude160513to160769 {b k x y : ℕ} (lo : 160513≤k) (hi : k<160769) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table160513 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor160553.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160553^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492975745^3*160553^2).trans z)) limit
  · apply FusedCofactor160649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492779331^3*160649^2).trans z)) limit
  · apply FusedCofactor160681.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160681^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492713904^3*160681^2).trans z)) limit
  · apply FusedCofactor160697.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160697^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492681198^3*160697^2).trans z)) limit
  · apply FusedCofactor160729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492615803^3*160729^2).trans z)) limit
  · apply FusedCofactor160753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492566771^3*160753^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor160801Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492468742 (-157601) 31920 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 492468742 926 22224 (-157601) 31920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-157601) 31920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-157601) 31920 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160801Form40

namespace FusedCofactor160801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492468742) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160801^2) : False := by
  apply PowerfulCofactorCharts.exclude 160801 492468742 402 [(-157601,31920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160801Form40.verified
end FusedCofactor160801

namespace FusedCofactor160817Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492436077 (-160785) 3208 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 492436077 926 22224 (-160785) 3208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-160785) 3208 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-160785) 3208 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160817Form4

namespace FusedCofactor160817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492436077) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160817^2) : False := by
  apply PowerfulCofactorCharts.exclude 160817 492436077 402 [(-160785,3208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160817Form4.verified
end FusedCofactor160817

namespace FusedCofactor160841Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492387090 (-159159) 23200 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 492387090 926 22224 (-159159) 23200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-159159) 23200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-159159) 23200 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160841Form29

namespace FusedCofactor160841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492387090) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160841^2) : False := by
  apply PowerfulCofactorCharts.exclude 160841 492387090 402 [(-159159,23200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160841Form29.verified
end FusedCofactor160841

namespace FusedCofactor160969Form213
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492126030 (-70231) 144840 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 492126030 926 22224 (-70231) 144840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70231) 144840 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x4000241a6002220cd14969181040840600029060260040520c4280020086004024201a00300e643518019c020060862042510004813c41909a0c104000615a8000241488a6006cc01c25062a20c040f430160022045108080080791a3583120102c8204a4a032704ce020004042408524008801092001210180018114084ca0ed894804202000a8b01108004805100000806e0434404448020204088800a81000468051c560044963084e22009918097408007202100e10001620820004149040408209061100408240088510c04000248025416100350402006b432a13a0868041cc209889c8320c00470c84509257800a628332414040501bd0000c040802073024050c80200a0809428426ec0520110aa2e00990b80060802f04406869b081c50ef20450201130850000000988700002a7462325520129549a084303a38200c132009c04050242258020040024a04c8000c091142b0f05400a6001c150a04000038400018a0005808115cd00831a0a090140841100098a8cc258640880844400a08005a00324160b5030a820304d106112114b42850422c034172a108184800000a18900464140914cda5d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70231) 144840 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor160969Form213

namespace FusedCofactor160969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492126030) (cop : x.Coprime y) (eq : x^4+y^4=b^3*160969^2) : False := by
  apply PowerfulCofactorCharts.exclude 160969 492126030 402 [(-70231,144840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor160969Form213.verified
end FusedCofactor160969

namespace FusedCofactor161009Form272
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492044519 (-13041) 160480 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 492044519 926 22224 (-13041) 160480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-13041) 160480 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-13041) 160480 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161009Form272

namespace FusedCofactor161009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492044519) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161009^2) : False := by
  apply PowerfulCofactorCharts.exclude 161009 492044519 402 [(-13041,160480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161009Form272.verified
end FusedCofactor161009

namespace FusedCofactor161017Form256
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 492028221 (-29945) 158208 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 492028221 926 22224 (-29945) 158208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29945) 158208 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29945) 158208 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161017Form256

namespace FusedCofactor161017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 492028221) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161017^2) : False := by
  apply PowerfulCofactorCharts.exclude 161017 492028221 402 [(-29945,158208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161017Form256.verified
end FusedCofactor161017

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table160769 : choices 20096 32 [160801,160817,160841,160969,161009,161017] #[7,43,3,23,0,3,0,5,3,0,13,3,5,19,3,349,11,3,37,29,3,7,5,3,53,0,3,5,7,3,0,0] := by unfold choices; decide +kernel
theorem exclude160769to161025 {b k x y : ℕ} (lo : 160769≤k) (hi : k<161025) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table160769 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor160801.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160801^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492468743^3*160801^2).trans z)) limit
  · apply FusedCofactor160817.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160817^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492436078^3*160817^2).trans z)) limit
  · apply FusedCofactor160841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492387091^3*160841^2).trans z)) limit
  · apply FusedCofactor160969.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (160969^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492126031^3*160969^2).trans z)) limit
  · apply FusedCofactor161009.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161009^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492044520^3*161009^2).trans z)) limit
  · apply FusedCofactor161017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤492028222^3*161017^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor161033Form148
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491995629 (-117225) 110408 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 491995629 926 22224 (-117225) 110408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-117225) 110408 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-117225) 110408 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161033Form148

namespace FusedCofactor161033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491995629) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161033^2) : False := by
  apply PowerfulCofactorCharts.exclude 161033 491995629 402 [(-117225,110408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161033Form148.verified
end FusedCofactor161033

namespace FusedCofactor161041Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491979335 (-152591) 51480 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 491979335 926 22224 (-152591) 51480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-152591) 51480 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-152591) 51480 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161041Form65

namespace FusedCofactor161041Form129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491979335 (-127759) 98040 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 491979335 926 22224 (-127759) 98040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-127759) 98040 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-127759) 98040 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161041Form129

namespace FusedCofactor161041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491979335) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161041^2) : False := by
  apply PowerfulCofactorCharts.exclude 161041 491979335 402 [(-152591,51480),(-127759,98040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor161041Form65.verified
  · exact FusedCofactor161041Form129.verified
end FusedCofactor161041

namespace FusedCofactor161089Form33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491881600 (-158911) 26400 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 491881600 926 22224 (-158911) 26400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-158911) 26400 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-158911) 26400 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161089Form33

namespace FusedCofactor161089Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491881600 (-132289) 91920 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 491881600 926 22224 (-132289) 91920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-132289) 91920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-132289) 91920 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161089Form120

namespace FusedCofactor161089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491881600) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161089^2) : False := by
  apply PowerfulCofactorCharts.exclude 161089 491881600 402 [(-158911,26400),(-132289,91920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor161089Form33.verified
  · exact FusedCofactor161089Form120.verified
end FusedCofactor161089

namespace FusedCofactor161137Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491783913 (-157265) 35112 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 491783913 926 22224 (-157265) 35112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-157265) 35112 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-157265) 35112 926 22224 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161137Form44

namespace FusedCofactor161137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491783913) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161137^2) : False := by
  apply PowerfulCofactorCharts.exclude 161137 491783913 402 [(-157265,35112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161137Form44.verified
end FusedCofactor161137

namespace FusedCofactor161201Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491653739 (-160401) 16040 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 491653739 924 22176 (-160401) 16040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-160401) 16040 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-160401) 16040 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161201Form20

namespace FusedCofactor161201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491653739) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161201^2) : False := by
  apply PowerfulCofactorCharts.exclude 161201 491653739 402 [(-160401,16040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161201Form20.verified
end FusedCofactor161201

namespace FusedCofactor161233Form87
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491588684 (-146095) 68208 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 491588684 924 22176 (-146095) 68208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-146095) 68208 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-146095) 68208 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161233Form87

namespace FusedCofactor161233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491588684) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161233^2) : False := by
  apply PowerfulCofactorCharts.exclude 161233 491588684 402 [(-146095,68208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161233Form87.verified
end FusedCofactor161233

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table161025 : choices 20128 32 [161033,161041,161089,161137,161201,161233] #[3,0,0,3,13,5,3,79,0,3,5,367,3,59,0,3,29,7,3,19,5,3,0,37,3,5,0,3,11,47,3,7] := by unfold choices; decide +kernel
theorem exclude161025to161281 {b k x y : ℕ} (lo : 161025≤k) (hi : k<161281) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table161025 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor161033.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161033^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491995630^3*161033^2).trans z)) limit
  · apply FusedCofactor161041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491979336^3*161041^2).trans z)) limit
  · apply FusedCofactor161089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491881601^3*161089^2).trans z)) limit
  · apply FusedCofactor161137.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161137^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491783914^3*161137^2).trans z)) limit
  · apply FusedCofactor161201.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161201^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491653740^3*161201^2).trans z)) limit
  · apply FusedCofactor161233.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161233^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491588685^3*161233^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor161281Form180
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491491143 (-96481) 129240 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 491491143 924 22176 (-96481) 129240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-96481) 129240 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-96481) 129240 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161281Form180

namespace FusedCofactor161281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491491143) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161281^2) : False := by
  apply PowerfulCofactorCharts.exclude 161281 491491143 402 [(-96481,129240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161281Form180.verified
end FusedCofactor161281

namespace FusedCofactor161321Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491409895 (-141321) 77800 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 491409895 924 22176 (-141321) 77800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-141321) 77800 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-141321) 77800 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161321Form100

namespace FusedCofactor161321Form236
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491409895 (-49929) 153400 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 491409895 924 22176 (-49929) 153400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49929) 153400 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49929) 153400 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161321Form236

namespace FusedCofactor161321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491409895) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161321^2) : False := by
  apply PowerfulCofactorCharts.exclude 161321 491409895 402 [(-141321,77800),(-49929,153400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor161321Form100.verified
  · exact FusedCofactor161321Form236.verified
end FusedCofactor161321

namespace FusedCofactor161377Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491296204 (-160225) 19248 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 491296204 924 22176 (-160225) 19248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-160225) 19248 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-160225) 19248 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161377Form24

namespace FusedCofactor161377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491296204) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161377^2) : False := by
  apply PowerfulCofactorCharts.exclude 161377 491296204 402 [(-160225,19248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161377Form24.verified
end FusedCofactor161377

namespace FusedCofactor161449Form168
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491150127 (-105001) 122640 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 491150127 924 22176 (-105001) 122640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-105001) 122640 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-105001) 122640 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161449Form168

namespace FusedCofactor161449Form243
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491150127 (-43351) 155520 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 491150127 924 22176 (-43351) 155520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-43351) 155520 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-43351) 155520 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161449Form243

namespace FusedCofactor161449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491150127) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161449^2) : False := by
  apply PowerfulCofactorCharts.exclude 161449 491150127 402 [(-105001,122640),(-43351,155520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor161449Form168.verified
  · exact FusedCofactor161449Form243.verified
end FusedCofactor161449

namespace FusedCofactor161521Form39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 491004159 (-158479) 31200 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 491004159 924 22176 (-158479) 31200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-158479) 31200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-158479) 31200 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161521Form39

namespace FusedCofactor161521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 491004159) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161521^2) : False := by
  apply PowerfulCofactorCharts.exclude 161521 491004159 402 [(-158479,31200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161521Form39.verified
end FusedCofactor161521

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table161281 : choices 20160 32 [161281,161321,161377,161449,161521] #[0,3,101,5,3,0,7,3,5,317,3,13,0,3,251,103,3,31,5,3,7,0,3,5,13,3,167,7,3,11,0,3] := by unfold choices; decide +kernel
theorem exclude161281to161537 {b k x y : ℕ} (lo : 161281≤k) (hi : k<161537) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table161281 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor161281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491491144^3*161281^2).trans z)) limit
  · apply FusedCofactor161321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491409896^3*161321^2).trans z)) limit
  · apply FusedCofactor161377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491296205^3*161377^2).trans z)) limit
  · apply FusedCofactor161449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491150128^3*161449^2).trans z)) limit
  · apply FusedCofactor161521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤491004160^3*161521^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor161561Form131
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490923112 (-127239) 99560 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 490923112 924 22176 (-127239) 99560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-127239) 99560 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x52040218508013100301424a8a24680c5008900462c0c0101405280260882060153022101018a2006039116180404520520620a2140240e0c0235a101123428d1000117810480114682989e20020064a0ba6000203380418000981146894c14413104904782d00a202828c048484051600e2c00012001a02d1800c00480040162461a00cda8008c0129104248944200100c0a0c208160420208c6088880000882cc532c2d10008b00a10280031664105aa0583144002c50000861a2194410004405c200051011222840680d00a021406408640824040143115b28000388104328901eb0214430802f430220a1321028724808a52c306a01084013800e0020000f86c20c058004c8490088008c25f04050d2085603210d1108c108b022571011010a21215910e0611404121228188201038994210249ca238480013804b601b020100175328c1181a001822000012c9004b4120700a206064ad00116500556a0000013100205808402c14322801a04a3088801b08010088360660408061a4952406880b1214002260040600b4091dca130809c08883120620b44d50801328600010806310a2dc8080a008c41800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-127239) 99560 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161561Form131

namespace FusedCofactor161561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490923112) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161561^2) : False := by
  apply PowerfulCofactorCharts.exclude 161561 490923112 402 [(-127239,99560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161561Form131.verified
end FusedCofactor161561

namespace FusedCofactor161569Form105
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490906907 (-139519) 81480 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 490906907 924 22176 (-139519) 81480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-139519) 81480 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-139519) 81480 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161569Form105

namespace FusedCofactor161569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490906907) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161569^2) : False := by
  apply PowerfulCofactorCharts.exclude 161569 490906907 402 [(-139519,81480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161569Form105.verified
end FusedCofactor161569

namespace FusedCofactor161641Form179
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490761119 (-97559) 128880 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 490761119 924 22176 (-97559) 128880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-97559) 128880 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-97559) 128880 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161641Form179

namespace FusedCofactor161641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490761119) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161641^2) : False := by
  apply PowerfulCofactorCharts.exclude 161641 490761119 403 [(-97559,128880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161641Form179.verified
end FusedCofactor161641

namespace FusedCofactor161729Form140
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490583081 (-122529) 105560 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 490583081 924 22176 (-122529) 105560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-122529) 105560 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-122529) 105560 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161729Form140

namespace FusedCofactor161729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490583081) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161729^2) : False := by
  apply PowerfulCofactorCharts.exclude 161729 490583081 403 [(-122529,105560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161729Form140.verified
end FusedCofactor161729

namespace FusedCofactor161753Form227
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490534553 (-58695) 150728 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 490534553 924 22176 (-58695) 150728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-58695) 150728 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-58695) 150728 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161753Form227

namespace FusedCofactor161753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490534553) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161753^2) : False := by
  apply PowerfulCofactorCharts.exclude 161753 490534553 403 [(-58695,150728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161753Form227.verified
end FusedCofactor161753

namespace FusedCofactor161761Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 490518380 (-110561) 118080 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 490518380 924 22176 (-110561) 118080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-110561) 118080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-110561) 118080 924 22176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor161761Form160

namespace FusedCofactor161761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 490518380) (cop : x.Coprime y) (eq : x^4+y^4=b^3*161761^2) : False := by
  apply PowerfulCofactorCharts.exclude 161761 490518380 403 [(-110561,118080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor161761Form160.verified
end FusedCofactor161761

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table161537 : choices 20192 32 [161561,161569,161641,161729,161753,161761] #[67,5,3,0,0,3,5,283,3,7,29,3,19,0,3,139,5,3,13,11,3,5,23,3,0,197,3,0,0,3,7,5] := by unfold choices; decide +kernel
theorem exclude161537to161793 {b k x y : ℕ} (lo : 161537≤k) (hi : k<161793) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table161537 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor161561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490923113^3*161561^2).trans z)) limit
  · apply FusedCofactor161569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490906908^3*161569^2).trans z)) limit
  · apply FusedCofactor161641.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161641^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490761120^3*161641^2).trans z)) limit
  · apply FusedCofactor161729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490583082^3*161729^2).trans z)) limit
  · apply FusedCofactor161753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490534554^3*161753^2).trans z)) limit
  · apply FusedCofactor161761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (161761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤490518381^3*161761^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt159745:k<160001
  · exact exclude159745to160001 (by omega) (by omega) pr co eq lim
  by_cases lt160001:k<160257
  · exact exclude160001to160257 (by omega) (by omega) pr co eq lim
  by_cases lt160257:k<160513
  · exact exclude160257to160513 (by omega) (by omega) pr co eq lim
  by_cases lt160513:k<160769
  · exact exclude160513to160769 (by omega) (by omega) pr co eq lim
  by_cases lt160769:k<161025
  · exact exclude160769to161025 (by omega) (by omega) pr co eq lim
  by_cases lt161025:k<161281
  · exact exclude161025to161281 (by omega) (by omega) pr co eq lim
  by_cases lt161281:k<161537
  · exact exclude161281to161537 (by omega) (by omega) pr co eq lim
  exact exclude161537to161793 (by omega) (by omega) pr co eq lim
