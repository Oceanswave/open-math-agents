import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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


namespace FusedCofactor3881Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5896696009 (-3081) 2360 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 5896696009 3200 76800 (-3081) 2360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3081) 2360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x112048007645500e0619330005082810114184248642bb46c34410400062510281041a8609dcc048c8003281003c0880034838a99028008930e8410819120310070e2428c4082a0c30811000287014984e0a29060048a5202a0104231332026086c02002948500720c1813020088f91051890843381121459cc8a008005437623c000044020080b0047c836030c3a100452c06238000b6c0086aa058005120ea11089881542425151400293180118a04c0026141505901108c10c0030ec9028cc212405a93803010a224d1712420021eb808580140845010a6043c404056a0000620096708304106400096549814a4810092828190c7c02c8001000880058230cc0c721840a2211021ce15a8640a0822100e4009019012a606004803816844882e0410308451029480ac12b0500244005864410083a542402008ec0292400182c0622c884408884ac0097680561720408129024843404982814150503c80141421606a1800e4089a11260001aa80a00c3c01a1140145211658046086618c002988d021b01820904493905904800a001c94185225000406815051040222c80002632024b2b59002922018154822b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3081) 2360 3200 76800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3881Form20

namespace FusedCofactor3881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5896696009) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3881^2) : False := by
  apply PowerfulCofactorCharts.exclude 3881 5896696009 63 [(-3081,2360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3881Form20.verified
end FusedCofactor3881

namespace FusedCofactor3889Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5888606567 (-3311) 2040 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 5888606567 3198 76752 (-3311) 2040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3311) 2040 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,7,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x101488001024e080002602400a440921100921042a0021263800002504104011010092005425011018000884c43000840242430462020000012902d0244310030000a021544194082010022605040c4021000b800814800d21018201809810060001422912c010160010800105503030105000410650104640100800001002a6129810190110042560000005aa8050060203800420060a1090101803300e001202002244e1000026000008063340198289060104221001002020706099020000106800a00086d20090210041045180122009708004182c40e002000401644003122116200000023442246001134010002003811a0c10008748022400c510410042048025b08002800b040000204c830702020040042210403048a0cc016630080000320000439122002024003806600c0404842830021000e020300500aad0000003521004404c040ca432a004000008040131040530410005040606055040008400340401a44a21400030040c80c020c0425800940800e8004201181050322004020814c115420280006004611205a04a400000202310612120108006119088000c0440521500248040440104105200000e3242002a1042480442481128012032000083920400089404000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x16d60000041490045a4492000060c985e140a213c0650408cc00201411011434117b00370c911181108100900836018500418350914820b8150982912b045020326701528214060012800468024018a00850828c2115084800e60a72081452840ea983241205a000a2120be428b38048980024080085848081130044241220a08400258420a2a000a02820083828e600333d906220a0028886208080210a0391ad9024088648019151400088915800040003c0e003905010807400374020a8001010000804610894ae04000000b3213181c8a150098100408888b04001871e45818460a021d0d6582201080408c0700c0404c51c403470a0392084051549c148080a506a09a34032a010c58084c800ec0080004c5814d1083100a901d008900c0244a2484110109081010420c961020c020610053826090338e81f00030405040490020d41441101020000ca030c1ecc020aa8c51820490c0040221598b92190120c6910b1888e809080030a0076e01e4c3a0c811b0b8040112750a00545170082448d0080324080045080c7684a4070944052001100c8244111507024105c40505b11103a0b4c69010c401263220420501b0b40a491232401b9c00950014034008441c0f14204002304a001100183180119408c030494217140a02165032a16a0a00097502321201328026020010420541b002010852297c1804244221b0190434086018010808aa200e186901a4500010a41048643010602000020d334530071520090ce488012900000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3311) 2040 3198 76752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3889Form17

namespace FusedCofactor3889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5888606567) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3889^2) : False := by
  apply PowerfulCofactorCharts.exclude 3889 5888606567 63 [(-3311,2040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3889Form17.verified
end FusedCofactor3889

namespace FusedCofactor3929Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5848571656 (-1479) 3640 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 5848571656 3188 76512 (-1479) 3640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1479) 3640 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1479) 3640 3188 76512 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3929Form35

namespace FusedCofactor3929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5848571656) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3929^2) : False := by
  apply PowerfulCofactorCharts.exclude 3929 5848571656 63 [(-1479,3640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3929Form35.verified
end FusedCofactor3929

namespace FusedCofactor3961Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5817029588 (-3239) 2280 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 5817029588 3178 76272 (-3239) 2280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3239) 2280 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,7,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,7,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3239) 2280 3178 76272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3961Form19

namespace FusedCofactor3961Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5817029588 (-89) 3960 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 5817029588 3178 76272 (-89) 3960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-89) 3960 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x8909c84784480000402690807118003102a1024b012607ccc108140085000c1808c38947036500c4058000806a8b00100da102006800aa1804c4018640980140603a0005089422610240401515003181200008493c0250e61a4200a081002682a00010a004c08d0080510372405b0008821515b02118805c2428c04c14290680410a090020500200a4641a5a64a800666118400ca208e0020b12096271600605400808100024d0098461141dc210900000423042971002848118410241a006f1b12048042ca220912101450641c10029a310020c2a292100c200470142668180028200444224403909080c0000ce080040304589009042822242854b0e9026080002110c049b22120441192111a028100010401749002441130c04211a0808002048004a04f09008ad040a10522518a9810408009040444602820450a080809020c68084410800214ca6c4538308041a048494001094000110f34400822a00e20d8c042a072094a802a04c018604048244230094141770005103003e0a01000b0864402983480082a140084830600104f0602a1000810101028006286c100415860304ae04211a00158120822b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-89) 3960 3178 76272 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3961Form44

namespace FusedCofactor3961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5817029588) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3961^2) : False := by
  apply PowerfulCofactorCharts.exclude 3961 5817029588 63 [(-3239,2280),(-89,3960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor3961Form19.verified
  · exact FusedCofactor3961Form44.verified
end FusedCofactor3961

namespace FusedCofactor3977Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5801417318 (-3465) 1952 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 5801417318 3174 76176 (-3465) 1952 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3465) 1952 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,7,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x2c505800160e302218448144c046429082d2043400860223819e24501002a00a618600854b8108011a3207010021611cac6840058421842a55200138a050002a001e8e0012e2403410c0084042d1211316010d0892c40d220c8a1a20420d401009871002b2c820402c28891043428cc800412489048d418e20260461008b200813d04204c0d914010c00c8b042090d61a8200281288093810516803250082c402b3043820408024166ad5162204410c020c000605e07001b0228d300033a11038092002084961c80c860448104c8c48c066816402030677c0044200910000901d28d2c88085251c80414840420404722c40c1600536110870224110c0c2394030288100191c06363021e603820300c202142218586c8404042d4610228005600059128088a640c8aa110004c8d410289028120614d8010050862320d98042006a140283e950102518a4288800e80968514058021002a0409280de2e0640a140a019182724480004e409081842ca09d00450520056242480a25b809400901640a41944006290641020b80c9308902020e1210078242608ac041c6114044002d1a811a34400810104aa8ac29022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3465) 1952 3174 76176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3977Form16

namespace FusedCofactor3977Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5801417318 (-2295) 3248 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 5801417318 3174 76176 (-2295) 3248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2295) 3248 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,7,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x4c08407014220145c42113114402843004226680020044e001281140402000022458848605450851a44842882b0200000d1520490740814119606a004400d026024241606006049b488330025da0098314004508443580000a51c08010bae0520b10272022035808c0140a00329086040100034019500d00408100324900e18509470a02800d209084092020421060448224809040861940200811003080341802809100d807e022194407814128690528218280114200187600040408011c221a00012285004002821210354040031882814040883c0c048347c0800f26801094c00493a94a522100c0036040a9da99064004930102b1540a448040110b2280212c5058002006004553840a0814148a40332308d382084808278a0d3001a512652a8201611420208101a0800668300e024a0f4114a040a31f02106310462411803b088e008226023c440010100028d00880e01980601921318b6108480004c04144a40820080a242232104c001b1921902000274301088228a83270018506048100001ca1a0934208823488232890042123530393610c100022961ba00180c0234102a200208400b550bb800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x142140283409120410653882000d110b402a890d4000404c8b0161000096804103c820ca2111588a008291381990000448904224e1058d8405200000813463c3005110551042051044580088012d2010080cd0984928120206095906003298385820320140900046840080674ba021430a009344140041300f0041405844460501102223c02808a11213102204841260440f0060e52080040070c40002724e0040d4002c110c343894c03701c0040005030011a03410064916020c70b000021422298029821950024012201514002141106a98c86148080018404e80228139420300225c201049089110c801a96097a08001000062664a00402a0650001d408321a805a442880e401a80008bd214300c301084c0430109480860741844001890003b80858181018140014828416c20354a20143201202d2c3095004100422004621421328608042a02840021023c510b8867a1a00008104022ce01415028150451225400d2c4148003285681001630c04004a0061a224c10e10018003689c0730a001a0806396c100800a000049982121c49981900040b2030311010891102a4e2031174070316300042802238032a8680202a21405100922541240e010110956240032240201258582074101012008c025284c1411890180404c9480e2048c8300a01a218a2186a800200300518a002432088cb40130002891968304064441451009804680419000026884256132d0005000518242805455600640083120c0130301025883158005a359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x1040100a11824200025a012080300004403091060408009010060314400010c08400285214080c004046024014121801480100a4002c8a4d2201e01082e920130180000022108d20150100005a100842401180a40025800009906780019991914c5000184016208011042208ac8d288003c3c943a40449071062e20832001042030200020670001070201c020288321081639654119284008a31180012008020800a100011400112c900209a14000441020a4428020a9f62c140aa1a094b5c0882809c112b84018811c8f01a800200140908009160680400941442000104c004046f842f924c8404000010c1030907015c41a023a12412017802090014902004105440200010012040a0fb62444a0e28503a01800a80003001720240281400d589d9b10c00b0c8900c0a1962549106428ea04b91b01060000c2440521014200204082004548801108408800440180822821ac943027982c06102400000c0841c40310221602a20812c05556b0ba9a0668008c0066640044404501204000b4216402611065b95080c0000068010160524184ed603a8001e2601e0282b0e4484163108020040020819a004a0002048408012444c448021000004190093d40cd81c262a0831048022ab082183c7548046f0e3010a08255120090028020800b8050e845a610426434224211d21801c600048fe400000400e0a8b108048006004108008118cb19cc20506004a89940108204080022012aa0a895c9038b18801487340c9012b24400f460d0144518b248a6080000cec200020805032a4040ea15a0c82058e8a1b28080791140648002d2d28c6b44820700f0ca4308887080c8199a709200cc29a022b490a6c054c40a10000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2295) 3248 3174 76176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3977Form29

namespace FusedCofactor3977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5801417318) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3977^2) : False := by
  apply PowerfulCofactorCharts.exclude 3977 5801417318 64 [(-3465,1952),(-2295,3248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor3977Form16.verified
  · exact FusedCofactor3977Form29.verified
end FusedCofactor3977

namespace FusedCofactor4001Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5778194193 (-801) 3920 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 5778194193 3168 76032 (-801) 3920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-801) 3920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,7,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-801) 3920 3168 76032 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4001Form40

namespace FusedCofactor4001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5778194193) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4001^2) : False := by
  apply PowerfulCofactorCharts.exclude 4001 5778194193 64 [(-801,3920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4001Form40.verified
end FusedCofactor4001

namespace FusedCofactor4049Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5732437344 (-2001) 3520 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 5732437344 3156 75744 (-2001) 3520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2001) 3520 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,8,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,7,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,6,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2001) 3520 3156 75744 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4049Form32

namespace FusedCofactor4049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5732437344) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4049^2) : False := by
  apply PowerfulCofactorCharts.exclude 4049 5732437344 64 [(-2001,3520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4049Form32.verified
end FusedCofactor4049

namespace FusedCofactor4057Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5724899001 (-2905) 2832 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 5724899001 3154 75696 (-2905) 2832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2905) 2832 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,7,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2905) 2832 3154 75696 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4057Form24

namespace FusedCofactor4057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5724899001) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4057^2) : False := by
  apply PowerfulCofactorCharts.exclude 4057 5724899001 64 [(-2905,2832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4057Form24.verified
end FusedCofactor4057

namespace FusedCofactor4073Form37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5709896389 (-1335) 3848 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 5709896389 3150 75600 (-1335) 3848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1335) 3848 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,7,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,6,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1335) 3848 3150 75600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4073Form37

namespace FusedCofactor4073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5709896389) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4073^2) : False := by
  apply PowerfulCofactorCharts.exclude 4073 5709896389 64 [(-1335,3848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4073Form37.verified
end FusedCofactor4073

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table3841 : choices 480 32 [3881,3889,3929,3961,3977,4001,4049,4057,4073] #[23,3,7,5,3,0,0,3,5,7,3,0,31,3,59,0,3,0,5,3,0,19,3,5,37,3,0,0,3,0,7,3] := by unfold choices; decide +kernel
theorem exclude3841to4097 {b k x y : ℕ} (lo : 3841≤k) (hi : k<4097) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table3841 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor3881.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3881^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5896696010^3*3881^2).trans z)) limit
  · apply FusedCofactor3889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5888606568^3*3889^2).trans z)) limit
  · apply FusedCofactor3929.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3929^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5848571657^3*3929^2).trans z)) limit
  · apply FusedCofactor3961.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3961^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5817029589^3*3961^2).trans z)) limit
  · apply FusedCofactor3977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5801417319^3*3977^2).trans z)) limit
  · apply FusedCofactor4001.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4001^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5778194194^3*4001^2).trans z)) limit
  · apply FusedCofactor4049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5732437345^3*4049^2).trans z)) limit
  · apply FusedCofactor4057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5724899002^3*4057^2).trans z)) limit
  · apply FusedCofactor4073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5709896390^3*4073^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor4097Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5687575723 (-4095) 128 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 5687575723 3144 75456 (-4095) 128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4095) 128 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,7,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,6,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x8080204824915380000402240019008a040847040348880420b021063a01900f010602588808000014814080040b00050000002002d02b002000008002002ac192840880a80090008800100888002800022000c7202487000a004a80302cac021081180853701012201447800890a49010882203808841102690000620040090801880400002180001cd4684510202020240021801055ec00090200000000619129c01004898411100004c00804400410108082090000238308840002c84a0806002008042008002c02818608ae20c4800000002022110109000000121200004400601800800c0300110000242400000048404422020000000091833a8830c0a01a0000021008020030086909a000108860e0000048208084041001100801900004c410c8900401ca40c3000000002048201bd50400c2001202020204510b15940000c200001008c0084801002300024b204410880e02208840492848800f1140224040765080c4084201a9a0600a900280070920261800220000a0008880400088004800e808810a4c1aa000000800002006a05a0020000005000681000814094000048088d2030407804c02e30420682100889601071081028004c001220100004e544920902008088ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4095) 128 3144 75456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4097Form1

namespace FusedCofactor4097Form31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5687575723 (-2175) 3472 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 5687575723 3144 75456 (-2175) 3472 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2175) 3472 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,7,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,6,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x1221e21390910062380425900806480d24085408c028400a0420ccf800e291c310183000040006808c029b04085b00800d156008c806154005805c06028019026189021910a44280004818c00a8a802019c2900f248400016400810500425ac40c80142000150da024ec08a0100621036a2a10440028320314243a011002414208058255a58262500400a0008621998005499048d04007104530400a81801a391a621900b24000810000024210ee0a21214008e9420c423d80160902086200445342012048d820e09828a021225454304008c594010a0388010c021222200414001816600c042427008911a20c0200107300050911050824024400010640970d2a88121136480c2200081405888498820890024ba008200101058842030c8243c81480048100a44a085020b510082400408206546050a20414062220884058c10240404a23653284001080a48481608043072cf088000290800c6c11c01510400940152904e05420090480818600c81000ee8282900c420020141f0030228012c194022610d0183048400a15041000854060f2080d851800502020207520c061a82008041206a001621085d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2175) 3472 3144 75456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4097Form31

namespace FusedCofactor4097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5687575723) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4097^2) : False := by
  apply PowerfulCofactorCharts.exclude 4097 5687575723 65 [(-4095,128),(-2175,3472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor4097Form1.verified
  · exact FusedCofactor4097Form31.verified
end FusedCofactor4097

namespace FusedCofactor4129Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5658151597 (-3071) 2760 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 5658151597 3136 75264 (-3071) 2760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3071) 2760 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,7,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3071) 2760 3136 75264 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4129Form23

namespace FusedCofactor4129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5658151597) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4129^2) : False := by
  apply PowerfulCofactorCharts.exclude 4129 5658151597 65 [(-3071,2760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4129Form23.verified
end FusedCofactor4129

namespace FusedCofactor4153Form43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5636331745 (-455) 4128 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 5636331745 3130 75120 (-455) 4128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-455) 4128 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,7,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-455) 4128 3130 75120 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4153Form43

namespace FusedCofactor4153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5636331745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4153^2) : False := by
  apply PowerfulCofactorCharts.exclude 4153 5636331745 65 [(-455,4128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4153Form43.verified
end FusedCofactor4153

namespace FusedCofactor4177Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5614721046 (-4015) 1152 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 5614721046 3124 74976 (-4015) 1152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4015) 1152 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0xfb0d381580440022000c4080211204b59219820b410085b55989100005800c621c81b1c60aa02840050200026a02062c39a202816009a002804000c2f199416050081201002606200200002d1201100104b00941309851cc1602020086800080080a10808401886400db035204898184809c11a93218c100f48ac054542a208000028a0200480482a2e0465eea20082641dc820ee20e12000e9809087160aa8446810008000c80c84449050580000043000633562201029c80148802c5b34470b50c282498a520130145c8064a4980a1c59600083278300c02400302400481a044020480002810d94800000000804000408a518000e054000241814382b12600a1c4219c04c903919402412114402020005840810040840150480001080a41001001044208409811850523544a3410800300480388000045060000d9000880842084082114c8500848a0ec520b18501ad68030080010044800664181f22442a00d84950a42f03ca00088d8012e00000004a705111145302450110c40420100050520432d914c10828a008002204100183420080040c808006380060801000543160145f60821040a1400a005d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x2481a394c45884c00580820583050080022440200002c40c06cc09241aad04c080462844020106240401872494068700625000821c550280002020005e110004848900406646a1280e302c0a018104a4d56198154810a0148404800001000b2050441026008208084a40a021225d4830be2200840124068c40c2e043892158459600008d087d180016202a9a20f3308c001004000982a1b4d0042009457822209500012548005000db78823407202010ccd0e242d80050a04018c076011414b6807b0086d53021009960400c05596f14021122228892c1c82c1100220001118622480088c04380808182084810aa231631c5000001ec01100c0248088900a080140403488a00028420c01014286ad10808a08d8920880110082a051042aa5185329085110002f040880a1b64519c2090bc06500a9840820200070408600d7544034084111d18400523c42604841d681824080408c006088002600c00c0c60a000a494420020300221258180500000094910000448300061190c9104280028820806410a1a00f2222c604240808960826000102cc50385ad00098000e40052960014000012180d71082000048400700082142c009111815004004880065195aa120c900055022190e10417a05830058b150181889a800420012180e4070394000052040210216450090438600369c010af244c200310f8a0002c002129840405213010d14fa2440051000c00422053800a0981291886232641107c24580a6124281009091000646006359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x4081034800ad81502000102268a1008d90882094ce010061040a2422008001202ca490800c40111064d1800040c0040a4190585420065c5921200821c044049204062822482020332324408010a01180c00a087890a00104028170940c9000ca420810a0d008a018884040f02c006883388084820014315211e9043010290c00c80a40061a122012430c20120003c41184e0a04c08200420050584270410900082038c480503070be020d022004400c0028980806048cd5240102824c001152863184081040187438005740420620100e420710910005ec800e0010c000a30205782a470002480c4200ab00910840098c20480aa21900d030153189d4010000005282100264900500a10825200018a970a2803c429060400830410401008282901a3159a002750182901601250226008d28410600ce008120e8008118031ca48b00400006a1092082000488402854ad041224424802ed100184554080c00512804041848280b201c6240880c60696888c20814040620a3014412080821808cc2241a5280a00091a20110001283131a8842a10010088bc808009180481213903e003a0c02140e8081208843c20820a0041421012a000011d47840009100b93640c010700002660d0a84001117454298042c080c2482b2c00070908420084405048780290a202d0422634250a48010688014d0012262011a40008d000191050140415208821187005084546a1924c00409800026080e5080405056884c01a062249b842202200098634603230100320805503006c108148129090080400530c2ea308001a202c08ce0a0a5115005049a1110462080049f110083488c0000b00035c32454a00c04940a0040792e01164729716b1d977e),
      (73,35,6,3,0x1eb22c742790b8d135f,0x1300238314a307100336342800b81d00142c6913f00608041803f2245a9c401108802395a2e0c382294a51070c1c04841f54002af82120886258c38c70c6918402471105606a088e2429100142db6d0a00225370894815a812910ec0fc1166012019a20fc0006322ea05744c6002700c83d430af04c03881a85290e7094a158142585262c0d192869080b260560606a064d032c885052b5282844d29a68c022004403165990891e0261901e24426365409230c4902a6c580332c4c48c8d3300621554a0e247052aa843424130d002c32090b4088a8d09690b15110310481948cc4a60482385622a9418295446a10a314834120b04a3145a807198264198e015848562266319911a84842984f086610f21942381410b4e1cb420a072001b63050a0c6d800694a6926201192594a4c996301224480c69930704808752b840483850590d1016808b09a0a82c86880b404584d050e09010ea570809070e4cb180912240634c99294d24c402324b2949000db182850636c00370282169c39684140e214c27843308790ca1090ac44cc6332235090d4038cc1320cc700ac146290682416094628c2b1154a0c14aa2350a209032919894c0904604454684b4858a88816848261a005864121690aaa50712382955423006658989191a6600d1b2a0491862481536221123c04c3203c4884cd3460110022018b2ce5910a0a56a505089a4059302b0303503268184b0a4c581a3250d2140d429487384a50ac08e01907a8615e0980700031917502ba2630011f822cc024033441f81b844a40ad4094887612200285b6da140044a1238882b035044712110c4b18718e18d230802420faa00157c10905c187045294a20e18382d4e2008844011cad1227e00c10083007e44b1a14005c0e800a1636600470629460e20067eb22c742790b8d135e),
      (79,28,6,3,0x130b409e755186fd2f37,0x6e0069402244500012221c5c0880144110820600114c04b84931400140dc095091d02042400a0100006b83c42a8030200120838198500010cd4038b81002008182984837a1500843190041235100844a12086022202806660222200016c542055010864c00002421e900a200640040856829c94013a0209a0052446092180410a54221a00824028ae201e200301c10220144c58d1900824298858141200840e610413820a008886e12440324004a1e0a040400007d011054a508048c8c0604088880019470034ca01408434c00460014ba708000220204100e11240220a26012105c0830a82098004093b640072041108400c2201896620061c600a0110c109031001580842283805d921619100624236e020040b04a4c405408c9060212560600008d082958a128c232080818052111d4002149a000c804920441600228819a28da0102041c12007614012030210f6b02339052528830100814092610ba00270418000609000a842921c30422d008882208957100092123d804090086a46180217060500014a0980ac040020e2400085a2495818c0798784400091a00401601089a25c4400104871312454615084080002a120044e0d06a002190008b01049200840ca84424504205008a8046401ab30d0064c2a68a4940000a006000c20a00f14e30212c02120101a0609a0a00414d4102252000844e04008094295094208046800885982910702010f4432002a11148a8e09204952220408084004315e0168b6b010200140c102715811a4021054cc04405203864905a100211920da0209c4841c21022901134023488a02200c271302b48000921043a8123500c870480c0a8c801400100b8103dc83000a845040930c344080800da4002014408309b903002a028a60440c003414c04e854088010c70080209780830402801714813a8a2c4a20905830068984044720240785418011241180e06a40e0104478400b10024b841c01a04544000280908498e004b00072348241a802804c421228c70c00603088884ac811888ac0c04004248240c92044aa3a0b20840088640f73480a10a041020080000000000000000000),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x1041c804040479009801021740d421900408ac609310000e0481260224d0084142204d4400411b001004a834253d142a842600180c0839d98520002e144250991330001d14800000183a08036191012c820c37023110090c040242c801410119280408080a02b0882010700280409c2a01042ca3460008008420040a5101812444640624274949b48420182210526287c4a4b2aa1282904410c5c1020801c9080a500854044204809208020602582560002bd2020e14019203251601080495c0f810d2e82c023c1c148c881943280c10002012019218098295802a8cc04f0058230215450600501c80080a060014a2089b0a800a90002c1f5681152810048520204012609104013498012d400004080a1b9081021000414220c8104150050001023988908062107450044200c0030200031836011882801070411410002328921040209918f2040cf20e220800e18200102044911092204e9290101302200331f64ce222aa44689450404202403080190401ca030404c08822415000b100880510003701550800208050a102203763008143c0c44e81a0242201082514218004105a220c900a0c000a01b046284052c980308872424168411883d0235e040010000402c5c00205152d4029d118e9822842100a885015aa0b260996610801b20760868004935e4400110610104031a5020310000400a260841a608041a30000ca0b362ac1e6800204c02060106370080042232a024c211e0248a10e309046006e302c464434610212c20be63018400d1a808c242af00884a182611671010af262058244b0240b0d230923a49020d0a01206c7ab340200b20d02010220c800200501942449410a52b3c01012d0901c6180204600009d803a080429485601a0c60412620a5048090288c410d8100810c048100280060001f1c04023401048289030940422ca0a200670f50014444a12b2d02d1480086886540065029202240050c500115a00000014141018724200018148004803904d09463180707350fc8040014000229030579bc1061a28011a115411a4813408ccc20a24032278d9050c80702001031141028e0601300c66a0290848b82640408c300841022d60808000b094e3110190004000081512925804a139c809153004203808559162c8019740800300010a0841520ba03249d00484234280850e3c5978c57f4ec8d015ce164),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0xf106e001414438112086491d42e005958200204e0864900008c40042042020b7220254440315082a04704e58348cc21401c3001c001e28d2400802001214268a820600d0040000a10828460092280326440c0e80096a4ce0128214844e615a4408410983c41014bc010044aa02742993240b0d4a28c188088901418c020a30222102000a410041e4a10101141c004200003442200c0a000020930260813111529000a8100200100001618f260c283e001592126041609c00429221b057b2090844300c049525a04680b5100201404a03420014140c08622244135e880260a22520e8841d2212698082106941a42011603464910198600210000600095e0648220250940201001123480180156dc62820ac8c0008c401808c00fd04110842004000200400708211082a020510800144040301208294021b00214081180d04868090008010226140c0404641104081600050182040239024800828022002ef005015c9a5820a3c02010089231020020800490720860245a2905c8ab00c08c01700022300200c39410830c8920ca601480a30010011d5400201c060084008334442c802010000cc04400480e425015145b130a444829caa302501030b042610280400219a42190c0004830304c30a35b010240254870020828012ac882005000a0512cc0a5924818000e0f838000c0924d2819a45029005002089aa400a08200701520120406d62861906060d000184c212cc200100a04121068604052062a9ca091128646d14540521380900118198000402009a111660801080301c0200155c4004004280940329824898608414f1802006220007401881806289d04a2d12030827049004820020462488040201e2800d2c9d405007ba002200a18009204e201020c050003408104413101018143220400800480b090580c408142006c2014a0824060101140008450202a08442087001002000100210844105f80188080118800189a820a31db5420c00962440040201485202209303d4800300004200304c044931603440212c14b042080cb24225c108b825222832008bd6411222308181514002160290140200456803102d25490180611084826f506c224a1001c8341032424d4003e0a183278c34000140020040a8004a54446408320648200002818022116000021001c1440404293c10041280020422206282018c040488808c18a2958681264ca17202a9100401e940411e0c84108112d4339109420a403992b4800b8181132601a2480310a084280001005803020a8b2142400200801218a3c001c0061c0142198960d3907102a0854601115212276820210210011880004130839020020d4d003a15c493082440e11414003b047a4c3c46fd594a6afd88f0c8),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0x200008881aa11000a80c080008180000022301038007111040082ac10410902002a00200280108052a000000a80818180608c00040710626802138000248002100113360040060042808020201826011884449820011000006230002441b100a0020400a082220040a2282500800f021a3400020086a0054040008c04039400010020109882838e10000801004a000048412412468200981402104004cb100090a02108090820f003008800480b2206264890010090000042480800a2808501234040c8080000500248c284a384000108042202132012098101001b2021a80340801034008a10020015600b2251014c8800008a0250031019080c80202a4400000090140204008170e42180c0010800c0052890a720100190015837004000000830082c10400128000c0264824000a0418c0043048518010008380c2003803085002010428800314060802012403b800102c0043080c622140352042001020a121a082024900011c10120842200c024840124108200810022022000240984108212880040012422080204240804842804021c30281220082202a4480009006104020160080486090082820040920024a101800190610608040840ac580410044800205141800388511020234003100c0405034080421c8b024208818000886c65200011410410a204080040052a2b1014a09031002924400201426208110040342200d40800060140060008000020009ac02a4c02012a1421000009405029088460500896202080621a8200148000004492002083821001e400080050400000447003c5402020151e007110000010500080013c00420e082002491000000940020ac230082023488050310884a050148000042142a4020192a01ac80020000080030014030000815802216010044082321402001124a0046048294046a2a500100081022841041440002531b088000c0882120689c210081605010180460016202044508e000c1450200091004100d1a81081008304304c000c042920024810020a0804830900803402010430048000912a0220802240a061c20100a10900812102008221240010008a4208410c8120002202200408020841240109201802210824041c400049202082c242820400210256014223180861001a04000ee012402008301460008a1040200508600e002180e0800400c5090610018c102800120932018000a4001041a08060800000100760d4004c0040272848a50018008400180c21387408010201404800000112a020098084c046005202880000899404522680354002004288016040081600ac2026c004040c824026420221008400010e290a189200500000809810162405080a28008092100000480400489323022680900088060078208480842028480046990010420140c8020b124124109000029004008000438e0a08c840200400014e010188001015002b0802000162c20780080520a228100222082801020028046c11200062300000440020c91108c40320c02020080a100300100366440042000920000e4200b2304701000188300c0c080a8000002a5008400a002002a00204841041aa080104447000e040622000000c080008180a800442ac0888000200000000000000000000000000),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0xc0811440810282120009402098810002cfb11211904a4785346b2028980915868e8829020e818100e4030208500100a4000428001e0cd0000880282001008188088c01040808812001b000048262a0c9410ef0580966061870254a08d22ab98c1a8200b210800050445000a860032820002c08d4c21c880441689150b5619083392108568830722cea00952824db41440179018023e0e000002800300202000d2b00c628400092708228000002210124045452524592277002085380f100a03452000884000018004650182980422100c8100210004034800016362901916219ba3e00285810484110000810188008a00148c108808200010104644011082500301a20082000806100a010012800818400018c2910020110420c0040083a016500008004410261a20000d00140084210860081105080030902a000474bd1909c041d00a4b80150122c6504014a423c0c1a48a68d29130739d22800d0976000c26000804a2a660c828f225eb18225101198a18281000000228000004140060025082019002480c101156c110881d02c261d2949400110a1010c00091040a4401201418744018d1180b4d4f822a52401664c4800035aa0714be8260121e1008031808000000404301b200020010100080482b04b4826a18692089020d33520a81c4d00972c216256464a48800a80524e120088f03b470e072058232a50900892b214e43c44829aa6080782393a20040153a2a0802b8000000218048000089d81a46b0422a17028005590c5e858290208200008002098820905c24022040a09e60f025ce94100048860001048c0cc028005008c1cb5916272a08040b72044020d0760002200880000620202248383ad00c02504d01a1de09483dc2c05905201805ae0e09220202300000880220003705820110276810082a72344d69c18805000a0198189040003089000414b9d207833c82810220121d048208c820008000208204a0d0bd184d5000a0742a2106b12c0dc880000900c20000000ea0082a2e54010022e4e20f00832aca0911e139426a48804852a620d027038716e07888024392500a8008929313523421a7480591c0a82566582048824b0c2b2096906a090080040400200026c06101000000080c6008043c240320be94702ad6000091933401252a20f959680c458c01170c14024011281044800184042844001494a5c321a05c088441b5440418092004c02085200300141000000a200000040a0c28cc4045220c6bd2278a098332a290080032180037485800a25ce70644a58b2892c181e21294010531a2405400e92805c101c84c5e9710002a04860008504408030842108014005800022c320411000800053402e0801001821044020044a18c00010c0800a400402804300800208022c06005208440113104040002080884189400288008c040800044109040d0a003e2ecc2344c04a363400009601000420040980422100ca0c0531000c0000108800251602804780e50820077224d1252515101240422000000a20872480010a31806a5800202006000a00000383e200c04f4011416d920a54802b9a270608b508424e6084c35685448b4110089c2195881a00020a60030a80051105000084268020ac18ceaa25882952070c3033480d07b8414982a320900006c0024088081040188808c08040020a00880005983c000a100012804005082060138040c0b8204a08b8b0d4480c8a026b1650f12904c42446f9a000408c820148002420a04081144081800000000000000000000000000),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x18034001a090095912e88d0a001c8a085922a20216c806300004004e6051540000040416308708350ca6c20401b438404440408100243a490010260020280a2b8000018541c009b0391300a8020390b20210050001aa00acc38488d13a058441c580c00180021443529908b882204230800e101130a00041205463041220223a0004006128c02d8800b600a00a1028002a081c29110237000024142110b08370011024a6418c2140541a267040026292802b10820405119071742a1000824801c48e05129054400b140101201d81846054cb08081054002d502c0900d1306c16100406f40c004848402513248ac005a2128180060a7804c00820210030602b31014000c60705060410448600a8409201000229e01046250002651c000a1d10488126780c29002842484c002028ec4004001520c4188220e0710a001a00180064d1ac8840309224f0840a53d0200890160653a1240020500158481000a133083640416378090200204113058434cc08828023000816490801101214308350115b80c640a202400a100120008c8d54d08d48811018441821110b8a000e4840982e90021023681115c0018189c00111278cd804228402182b00406104881304c8081b00048005b2b8d003c50011c2108201028a16604c108900a1000004b18a20611832504b040445a00220013c0080830c400a4e90142021542801a500222c284800489003590805101040202a42299b120800858340a150033201c00308048184240004484e0486089244c0a0308800004064b5c80a900031800802120112828410686700aa0442953218010426009061c241b002283201081402834401240185000008c8204685c50b02182695ca42011a0100107a00482040400f400150b086c80a2296011d000089832f0002c090200c840320887a8c10604107520c000d000000052482a378008990c011c8014118de409241080000463440003c3a6251010c0400a48468ba50520c007141002100914011a1a83430c082420c0180011032500134290051070508a486002111c0248228d53781002068102c880018188a3a401380f0841052e0346204e0d4820c104080244040024382028cc892880210c80a1589818401d204b0840225310c0c08123a0234010102b4844710100088018b4480307210042128a614084d4c9a8000401a3440c0102a8220020104008fb0829e0415802022109010615e05c010284288c004224814a014086c5082830003401a29040400901822480ce011058004a02918048800011c5ac4740d1200205502210008c24a4084880a2888129208440660194140010500922c43059408064012500104180684962c40c001c0909e20504130200802a5c0621085c0044c0210088000127582a20c000c807005250019d40080329a0192344880803391224482001441920208404102125a1601180560803dc40200711432248021321a0a38092028c2a20243205201c4487090800400282c21140ad100046813110201e504002f1a2100000480d20186a0148300e1020208218180948b002031881020a14c08050500a4c228da86040222080001042084040008624d80a13049088872142200840800e210e0a81000a0216c250a2c178011051a00044c408121a044131850e01e81a74450420922020024306a310043001cd00022406c80d04008322c1128130880184014100680c1200094a3108a8088022c0524031190d86000c00068c09c14d034004944111d04eb204000921458184a0800062094140121908242290201a282055320202219b088c80520012271200081984502a81015102280020c04340052c69c7f16eea4269bda889701c68),
      (107,29,5,2,0x27816ea9821633397be6a897e1b,0x11a6b80103202085888a41443800822000a00cd020b42021008039588721804c619310022d81100105080352548b1490373004840040422840020122581040240829e000322128c08004080104a2a4844302000404843b60080405604500829004045060980488082224029632b4680949c0cc01a000004440a9b300020a03794802cc200124019e04440281011064118b940cc541104a108a011984100c8758448c10a10062211b330448212112829720610520800605360670222004281c00c2a0942080c92028008349280816c044c08c510b090080140640010101702992c0800c10011008b00a0aa01118821025087533d48000369c850004006102040100a05000307802a3208408491902001cd16824010050500040209400022563444180010800582458809453901000aca550014424a000ac2031029020500201421c000008d745879201094056832020110104303b480e1800088050083868109928209160178210010b06130228009402080202c8808909e80080542820012b640118ac038239c29120f82d9008205020180040290040acc040003521602084102800385825020c800001a428804501681aca480c508400f40b02028e0981028c390820e60c0304025002429010480ba9123229930541144091081812d50f8803101043821a0890c6818602089b8c00200c7008a0840824444002e00c042142c4003800f0e805c04c020e441070d005109180130424ca0cc0438c4166f800453008132128022c1e20115b01a40006e003022808198420db00540000004c2810804820633003d79040002b402345200941c440a3008232c4000100000480300830200c4a2427208c01440a554084123044815854060aa345294402a34283a04003001a0a800428cc0b13000060a288c75068e200d2220040040085c200110c0209184008086c840094100d041460154a84618002d01248252812c80600441250c01aa24500f600184003105504002210e098809008411674001c090010001a10a8000a30562b0911c07004e0453004905582d109b731406208020000000004012c0906203890196181106e00903600048144422000844042402005880034b080800551842090203254110332608868d90104040d1a824588050c010d8d4901811e2511040c020000011a402450846033090cb08f4010504820440065101143700220040210503288246058e0020020010d8800a00834080020190086c08890000ba0444020010d0400442b5005064950c51600a0000061115416311d06a00409449004020050306007244c4224c00214c0480a12120000a08802004100e182460084b0809200380010080029870a099002a0c1500820d089600190000262800900034d1288420264384914286115010142710013990981a0588840044c8140820978004c018022049058a11800011344409090800080c08413a0b005a2863510e400454c28000201040424009e5024189206048700801824601283c2c802440002a42d9403808200602230200e62e0182c410210300b1b014a8b1089084008188280404080283800660a890b030025f052021a20e00c300b1a01028091740c853482044004802828941458664a10e000904d09088202a80800680021706110400045019e44142d38212c919605362908a01481108058c00520918180090008186400410809059c865a040600586143411456212041a2210020000c001490050131388000060004834491412020086089c0cc300604140800901004028a0048601012b3800c1104ae18800c0020810064060109082500f30d000184054000405041301440611924111682a2c0130a8a28204808a60068d8801921c01250050343000a7884950042538809611a3202dc900a03700015060a91414800064080008426884004ec0100458a8288090080210400040a8434221020885c4d0e701984088c850c0a540100c0680000587e91567de9ccc6841957681e4),
      (109,25,5,2,0x1752639f4e85b003685cbe7192bb,0x71088480001910c32b804710d44c0111481c000005200c1c101200c8490035023262044c0b1611051020556220512014123db028402c02d343551085408401a140280486b400049010050010c62300012408008d40899880e019953220160a244109a81000402042114040051250a360543b10140040891c54840984100000430213801856000900d819280000008208b02290880404682e0100618431c800a0389124c40101060a030c014000c20114232e0e540a0208000042225008000840c3c3089060c090c114180353018206010838405951c356310408020112c000511914048821080812290640820000000462215800918602904000d0400480604202086c08050e4240844158380e414162d064244202206d1044122602e232808c002200400048cc1b7dc0b4a040f830518408000a11000800114c044140081100211208384015022c0ba489601022e120d1000063801413d8908880a84263542200152c5380620c90b1cc1008411c000a80028009900db027c141421388867d30082307c400020e50c04208a81316160011002012c0400000294c54200a4134e1420015505121041040284100005000252845250661220805601818a00400512000190d622260590c24c20003121848208400090321da0929009e134341086a6000aca5a806485420100942040304310440014010b20212817aa24304d03491040168820124000409120214800050061c802022e700551000480002c9300001810398140924094800200052400060103826850424804184000028801082988d1a1808004916926128902060441200125500400434801010a06044190244c8924042f1046a42a01280a8034a3028907c0b006050040003028014100902a400862e400377041a80240ce402183002e95ae003539a20451800c02780000480010808c00c0070089e300004880088a02200740380a2c08000848240018180204020a8004299026004010501841110e00011109283028028205104848040000a8409c9c810a8000100909045020a00a060a484440003844410c050401003204ca1000a82010200c0c0012090800081a280e0170022028880089000063c880700180188084000940000f201800c51022ce56003ad4ba0060c2013981200ac107760003a308012a048041400a06000100d0300681f048a0629600a80a402a12b1047a101248991204c1103008404009610010055240024110312048a4324b44900080c2c588ca004008a000010c100921050b20e040300012500020009481248140ce040c0000649a000090004550073a202009c300500009420244810081240208b4010449605906122af00a42026840140011046106010234804021509300ad29a80032b084161643c804a482dc26048001082090c2460002192184d03222358480002450010028c0c03500822433052510a5200050000410a010411424505540021439641280215194200000101a4020044003434640ac821018538200011f06208065f3088e4214141f206d804c800a000a8001c41080419c684982300e51a5400221563210a8088848de41400e30000458243a204034892e81a0054010e08244200440801411019440008004428000810c5060f810a9681df6c198900010022001880a623a0322411045b022021121305a34141380e0d411081213850080b0820210300900105800104a030c4800d4223100000002081304a240808420890144c450001a440202810463561c54d010e08403020c065600c1441848183048861e181000008052221000008202815383a621440218001401860283040401392448e028009c610c300403a0b00100884a20688208000000a4c0d804800350c00e4206100000410cc10951c48810014046e15036285045001014421020100040ac841132834022654cc03808cc88158800012400062318400500404900016f0900a0142c010815084556165a01a010a06de241402450223550204504434681910232620560049090024041c18025000001c0944401d15847100ea61844c000090884708ad9c60b17a4ffc97a3418e6d44),
      (113,73,5,2,0x1a75e89ae2121f33e1211d645eb97,0x2020096054c6c480000a5010dd012100010000324d8004c43cad9404c071480230130043840004bb410421004008280842a82228a1c9041c7c844512494008200941840260310c02a5484410000923e28841c00800091b00e4853004218181a02010a720420206202210a930801804a91a1429068025ca00001800355020675410248c04e04904124e0002908112609441008a400459c820622044748203bb0664300c04a840002000041200514106824680824520ac04980210e051e000b704120441c0220e0008810a9a2000c72c9c10001a0563208681200100a50108232180e201c4d08008c0e1a0000910196148004401b040051288898456110a0a84188212a00860480b0409452580844c00c2092e1014000635802410d0c20404c004040250a5410172d100490da0b86406004a0212110c080ed4800090100411464a690c1200216c1009222159514005070401400004005893051000a30c942148a8090e204120020c48c600622d100924e0501308048881849014e96010201a800900c215080c40fd00020211610020c06162068432206150048925280a823830a84091105101a200088307004480600300805c1304d11c6709c10090251202c300a0006a02624510a44008a80b108108014268a20054041460908000b09e009d20013a8c01602524420005150208d020202424a00859ca04808026406327000018c2203846152020092c28482400729009006199088218a50021807600a60c2140520002088817808c0414000a1689a010431d00c0295a53804082864104210420840225421c81220c880494008a86288480010cb1240205188809c044541200800c324016518211d0852c002500201248ad211003a8211b20000404659c4e18220a20906800c20004024066c24088010124481031090e2500cd140048801ac1090100cc5044401013268010400230015a40b705032206802824d81241c82462600020a8080da0804b0900a8950034004a681f01000e024328808100348618210044421628540c08c448084c31150824c000c96a308a0410901200524d202485100d8803c006020a10807918002ab8c0001403004640908a884813100601400018eaa000c4f108428203001e008d8045092025925002404841028862b49800192085046190809118818150a34211100420c30960040808a61203800407c0b29001600548a8048690082d8080a820003231209c1240d920a00b022605076812d400620010400b264042111051980404841ac008900145980523848460409124040088121b30120100021800b048228220c391cd3101000026c420ae004425a8924000052001a5085c420c534012618018024151101c8088c50201246984000908a30a8801490089822409c21122010821042104130a08100e52d6a01805c610402c8b4280014101880f4088820002501421832803700c200528c20884cc3004804a70012090a1a48020254310e02218c00007063013200809029cd080292120203058820545000211252034018ae40025c803c868000848314101500228b2140084084680a880112845123002b00028061a02452048041c8731c4590641d008060030091007060880022c0450444810a860e20a80a5648900543022610b0234301820041442020005f8118085421804800ad0204034b940490c08890086405031248045a23003189182002410238480a8942149862800450648d001020014010705001454d422248041b420024184b293144100404800095b00818442420290030130e82d8490445a7404152852010100190102185841200d6300014043a482180191080d25148106809030802a4208c102828443510c888a4500106c0110049434c04480002c38188008591c00380c26208405280400240b08263502c00041c9a7180022ca8408800382201c1102410768003c50384200c901a82512080b120b04145002412000200010a90180613306ee020961102230209cd1001288041148324c084a0003924104903901892041533020556000c000029d200b04a142c4a900c00864a8422023020210272840202c0c0c210065093806c48080801c108a3e2480004110952a01846032010c148020801492451109d1c1049c28a220aa1080a0801004310416e900010e1006406200947011014da9e119000d9260000400042405d840528000091b19503480202258a17651dede0cc1edee29ba1468),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0x54215c91800001088898883020404408313024a1317043814200080008090060620080125e105800810e66880448e1608d030500043044010521152090054a006800681240a61412c0840595a96081003404802a4a0a2124115c09203b408a10121246458a92120020965862280a1000c05982058099820020900508983200146040c40070a48cc4c2080004600880823c4020081448a18cb220ce142110805840000e101094840042c10808419b2208059088b84020864412e68844242300000541a043290118100204a888283501000304218e18b41a134264412601846148081120440604003841160542a0040000520031c1400c803160a043c34004008000004f05d31118121000048a4e2029183c021020501000081f00443060542502020341000c834000401461b49200e02c27d212002c2a00c8031090c06408000a06a080208a425050a101d80a0108114018022800807401200900e1b2c2068820380816433198841401240749100e084800936b0a60604d4812080602c0020da0a004ba08044241068848000818a0008000131009662030250661028981008004805a68e802001043ac3a433180a3008288070a180c01c25e0140e518008205744060a0284814213822870584940112e00840818b040898122214001827f3d008020908200002406484000a02200002809b0422000d03f80398000058893100a0020a07448841459111292a4080a0408200800000105d2033592f0300098048a0515a003010881e80c40020200441016005fa8004090806801b00098162508100000a586251811a00805410128c1100040804008d1a01a28820d240122a0ad006002614401282450f41202a2254002c700417d184218428000e5804c01304012408d828102849014015006042088008c42214c400e8a004224044944002d2841829290801052120439a434ac801019200016080042e40a28268020b0002411004c41054a5a25a1025e04820b46048048805408248011e982585814e0a20100408468141398004204a10800a540868986000824125144f00463c01203426002084004c0c8b01900006380808060851c40a642008304544006000b070c10080496801352110e24061a084aa460002804208800a0b0581022061b401e0a2080c01c0dd4c012802c18c0a0103000040800812e22813e61c42d6c0a041a3398880009480804680c18066c106284405a80248ae404088152a4c81e00020450830a61a4046200141c700a8885820408c021197b01202340ac408a44833f814050401000c1d40e8200400b8b84118002121a4548202421088400140e5028423208048bc2489204110140200810415550759000a48200c0041006204021109811d411a3040610314107061808204288002aaa44002e1e50010040408a050813020835a02c48004e4c012a0289860610d018808e48080848264823718101110b9104925630444ab044006c8004040804ca89200428688a0c22a800280020030088018220b4c802446208900950000c1602010ea64003909114402000742204010060101c098050a22049638020800309021000b340000b3d5444020a04111002900004c923001902180869642031c84b100c0a30000200008cc11c011a462114a8004120200406954261239412cc0f20101a20220300240289208004080836e1001e71490020c8800492495090404c620465908803e8800861403325d821224010480313dc00100008a2000a40c1310a00806701500003a09b55108282c03040a3880441080dc044060a00050800325083080018c1000c8d1400e41738105001903047400c2026840b3900810042a606200004852120c0409187080198266200441b1280c241101310949b01000800cd304c2100942a4e30c43883340021806804308a00420a195020840445048022b0801630620020a211402404808260440d04c8cc900981714889020cd2208a20618a301800218fa10092010d6a808881888581915000600a090a924024d30140090ea20b04248a019b000de00000220e400ee1c63210278802044985482e4a400010802100862109460010282034041004489511794489164c9000844931880c81c6ac1401c0a02a8400400e024500f001a0054549392a1282809042825328414a0800400401a02a010714001008a035096180842118430026400006002940848990950100a441410268c50380110060516128580240089e245889700d0812a0248001a41b6402009272914008468000b40f0421205781000006610368008a004c00212040a40e288005800210409160d81d130512e08088540295400c62400422850a02950225151950121812c04c812058042090020170082250082aa0a10a8480228ca2904760409e2a2a220010c8e4e00040c5702004130014c0f25416840e0000a0a6910c00a1910000a018284a0001890a1d7685a900c4030300099c662082c3040ee541000000b10922108414181001c64085240a2060010118840ad0ac4142364302018b60086030c110600016028018c843c4002040212884072280c0121631d4d2003804860a108120410b1112284308100702ddd402b3002110018000122a022f0092003098c028c9638540010200441f8c4030942008024210c01441099106a0c8109120100460a8602021252018012268024c2100c0584804088104245502410c412a1a96000400e801120264e04029ca21001391111081591410a02004c104201ce40038045301ae41180820502a2060b018043c08901d11a810b44a500300268d5f663be69680e8fe96982399054e8),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x1504444100c990201504004210801d201462500a482c2016d4410bb214110a241419438004440c0040860c9142200024063141618800c108832a030061800401024a100c8100018844564164402c4001d10046048418865520c202aa042a1010cf5486d181482d000061a008c44200040048030043908a5001a52444244a1c908b4a58131203042029200100026050160152802d16435e0e32245164307008100140e020003110406980014884322209028c406018015c010104c8153042004048022500a600330820150008d30182d0001105e4004b08340f282c13a8a0810d8058010412501030b0030260a24021490c244200212104018902044901108201d40030ce00a0ae0722488a2c00c00c029c0204d707c00a28ce0005602044400953967144580e1028802a830652c800488019382a1062ae4240010048c400d3225a000a010c0c48824a2410252009150402001183e10200226253108e0415a0814114880619a40712801800027d2c201f87a80c050650000d70000d940e0c0d2a10a263028e0714a0104801009010148509049d580804c01083052105424820b8c22b72041441103528281c0d00141a00080941044208c02400a2b918110700055000400349a014088090332cd00982584812d53208a08204c104a20502146884082d47124c89226c80b00810a5d9324806d110b017032089009310004a0840200520621bd0a52c0a12e4581400008040982318119007000485e2052044000488010884803830600210100fb988d4a81844f208814c00080001204002921320110081861a46802031404001082073718044502000106883a49844d212447618a01064c12381a8080200500910500808000000109529c04a1049a910005161818104c9039245c00833290d111828c019000c040c8013720881189014002001164e0209814f84109144400359008e02138f001c0021001c350308c0cc00254200407880e028847304030401040a2904804082b400311401d02220900400282950280844d8144908c71000024000e8182c20000ba91a92409001a85d41120a72c0040024100840002c01a903930040080829608e2860e206151410800041620102094a02041504047115a095e00120a510603094a6024a00017909841a5602126943089282c002080a4c00130637604290008818008a410a01f2463110401202088a08200200de01a6206702780104801008f384cd0080004c5002740612094107201000844059a0901500809a40001f41cc8280b113c2c0e7a030208200862831210b0820da9518400a24c080841110441048841651064082e50184580700500060003212800494108a040120c048950040b09542802c004201c3188040402415c3010050004c4111408200a8048060c5b080010286400c82385c0a0acba84042100200c04100a0028122000d220822a04d5040502920080030b0701082701484aa704821000042a00006891e041589483830200a5ac2054218105472040f2024b982008c002982608c4326d1b20282af150056623289001400102014401212934d0002490c1492d153a6400c6389b9321402c0801007b227000481421509114688400928e0c583180c2831821a0896104253e0155408626c004e40015191cc300241287104805840881941c69040408040000548300102829c0c69001f83800208111908002215009a1822d010503438841a080082a854b070346620130d98c0884000208450291800803160035055918121404445146c3cc4628002a080a44c8409c276c0060241242311201086b28610c9660c0000220003882c04a801802012c01902411028300018400a322a08645480298220152a20634a084ad0d4160460120444996203e005e8099053c0a0808a218016100010a1080049084c20102d4702f7780004014631f50620002800588ab00428ad4131da208843040a8260415a01188242a451308b0a05e040181c330604300a70214b481d8087220092007538084180911010c00204bb840a12010404c10420471328b80a58408ce6203201c0100e041c1960280129424100881000008b249c4e0685980000844000002acadaa3115d20a888c1e4130588940ac64e0000484c30191660090000401c128c0104380202280301a9000e20253302a0a20fc3624c040402ae0046029d6930818584020c55128800016aa003e62c6040c1042e1d8005681202730899140316443826004431c8d04810980010e92902840010627a0001801a5026004c4841c24408281005a2080002018604c00504803420803c421c22108042020500000444b00296c824a54802802e60c654300344004e35400b3c02401c404146d00401a28ac301a960409061a090d4114060aa201312000400423c940a0006c4880c80c4c080008c4258103c1d689c3499100261c180100830002151108020500991c020025101400084202005a12c6a4041b000202858c502090090909680207623412000407052394081702b449b1001059011a9042614054205591403a51290100100211c68480d0065060001112a406890000886324400a601023400a49014155f002089845014001584402440810080810e318c728808130c6a409874218020210c5a952219058204040a10a5b8082c1884500d20000020114400c1302078194559880002ba5c9200801c52c870240239100c2362ac3913050240d8812041888d80620d214004c034228589480d301c8856051103032a405000202890006160a210243100a6100088035a486b6d702a0380a04c34804240102140000a40f005128110920010504de19b09364906190014818c10c0a1002081400101818022025c2910f048c00108880ab322002304064b6848f2d1334530808c0346006304c28a990605204340383e248250420fa44080021e8488920004823a5041480210812101012013340b002f0060993028c814c512ec082062000000000000000000000000000000000),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x6024228e0204808640dc6262299a0e800a080528a90e030b121720a1a2043a20105400a2c50032430000e0011811000027a202118a92002641b213104817a2034011c041a0000bea20808080920009800821a8a3046e00001181b404c080014104034aa20201a8120a04011121e11240fc4842160084aa81804870119ae30200038d0400d1e900480818100608cc1288789a2948e424c1040820d300000020b15511210210a2302212801920a4142260864840029138c8106c4829240515008800800840528873660204160012091801008528010020f120586214120040d318006ba819200c0200ca4041205d2263268122d94309c40278000001025504a2a1100052a02c900d400068d0fb35814009204000a2c807808701c4400720821551b270a030a25220c8202f08121c3c00c11810250a400421141031a842900eb829a9094103018214c142008022020281021340c6644040601304668021030d0820312224620080005043209186a06c2101850a380d241224859600300400581906824080013a021105010c8224604ec28a1a10020018008a100401198662e0810300000d02510d422842426a43003ac0d20008e00a1204c9108200400837400056020500840431088028c642080200164140782208051951920058e982021e0006150181000a0400060080e1037509324be1051000410114d04609c8905c26022300a26111320084090a425100800231504008404a2028846bb38289b410c80014648201104200411c9855384000000403500807840c0800001b8314300205d88890a7c20ad40a002100902480d82061a1001f8610400231008340b903ac4101281490a10081174892024271561000710251c8241102934047023184002a26a10260e620c021c85190068400327740035844aaa1052350248810804200522100c41600c68900281a0a090900080008198461081800182804128b188a01c08025020043c0860707180a030040214014408b0860009042990241054282002440a40004e00c816302b04078871900871609204d08c020208118a000240882914104130324524d002001400086a200065080d04885120a000e48509008408c0826002160409340c01412010104a50004353601901108510081021c64029c0f90204148280fc1202a8068d0520d85813d88120260094208020a22009270448182104002002700c8944840832601c20009793480946102000018150020009d00058842015481000a04023104280ac947c4802020044720290a0c42003004020000a800522060380f2122585080402200288880e586004408a57a21a102100204ea506501400825182103600238042611000824000a050064402a5080428a88912086820844c441210851342082011d9f061c800803195f0060ac60608008ac024a00424616c000278400182c4d8424ec020001a0521686a813098580406041410202908c80184011240a9095008a083205191815860124a80c9024a28c118128211010048d1b596152011020308b894c5420105c42211c20c800321c4040040100000c0042dc905024444bf00c06005140804906803ae800100c022806c0021408b8a020202080735aa942442368880088b6211214aad6700820202028e88142001b00a201804000bae00b04900814500301807e9111205049da100180000401001011c260009821c42211d0402151948e88602044025434d6c58900404420a40c418a29204980a924030d40c4c50260828805484a81244010c009884a0204141030100d0c8640ab0b42502c000201b9210d91a0c0010f20001b431210029201a880083031a83007d4c6008009c307cdc402082164508424111910820b0824488a8a100852a0113005028001208004432100e200360420c5208014053052b9020042042c22f5288110030d380888a00220100850d2242780e030225000a8000201006002118284a02711002020091f149a80a1046201028004095402108d0005c800200540c000020431480964f480021c032608109148980720020010420c09107248022282008214803202408de40d0d825058b00aa0241f80a09410204f81ca0131c20408045084404c036561000529040402414018164810342003208188108048509380028245089058085300022b080014002005925126064104144a0881200028c40820201885902483470804c708f0106a06340980390001281120020a15041204ca1048003086881140142010060280c70703081e10020520081c0288c68a4100a0c000c084310cc080008004848282c0a0048b180341180422500210084089205625042aa910d600177260010b004c509c2018233832042b22a0010c620710164a0441209c5204700043547212024897440804284940a40411ae04e8160804620010430fc0042c3020d8092048042002815a821f284888dd020061460ec0000081810f0080560100000010e550c9c410021044020931400098416c8a0e6eb108a0229010801054620008045212848108026444322806220321d0489c8310594404100045043e926485760438080300010280040c05430003c2020cb8d0024c54c5008220f01413400200821318a0088461010805020350001760801002084499024280388002581ae00612b21210a21584520580000604083a330cc40100428800c0020042c28a1b903122098405044202e40008120b04c0d0010060034d0922412580e2850c0421b02b0c482610500008023122246020858604200b31064030101133181642040a02022008021419420c06041484aca0eb804a10ac604144210012852040c41801e1c24087a020982252286028726c5542082700111c07080f009a2800102480140d66f858b000158049a02a5000442a29055204000000f2011c8614da240b263225d02410129802018024c0aeb000c6581002414230d02478200400a5080400c482400341020336708a50108008008805450124a091b04098e44a001093083221412824c00a42206228420424455468200000065820810419213894a2c8f08a4198830040c0809004bc5801058e0002063acc4070900c0aa90803421091f812443c244401028240ac02022a96010414000819016c0c400003b10628ac20800c80024808080822be80002c101c4016022f409046426c1320024a8c42022f20000440c4003800061260051a2801504022e1022c28274246860384a8a50082800b82cca23231d813080902038a212030000000000000000000000000000000000000),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x184ae02006822000336c100801016038088610020101c0b0279443005050401b5c50282070902093c1320005000905ca0500226669d486432090509132200400102000a8408a3080000161a5c828485382291000820600c3348028a210100402c206305013440a104831e0807020040302a28a94024e8c00100198044320a28a026250820ac8c10828600901304a090d0080287005040a800686c18045aa72041d4bc020140140b8c0002008112140514a200480044094048b10401703842838508a8a0111080498618020427442241628805308c48860d38cb0920140080000028143802080d21d4008000810436b90b2a0489102024000804b3a53824904780052800f22148119010108782021900b000851a810a420056c8286204414001698700972900040d1425251402050346108082a0d2ab100082400c8480940840954a8a1a4a8050a1828420c801148c0b44c08a80480062480c00049229108600200425004ba3690052292205438086800280080c25612a11032d00e61818880082e4030a408518061055850029c21248806c0330e1103005c002460001a50401210a00082d8221609100a605220300c42084684b021022a1513a0e00419c840003898042216a02622c5204024e4407cb310000044200620a4152205151c0040500288000511c087d0a18990808544960c08008004210013104c4041752003100c8aaa10010008a00642888e041058210c202264300022460c81000f9005b08004a0a1040724c01d8014e00a18512a00c109a0080020b806cc86058114614100102001020688904010a4e1894e2329009a58e00a1000190a42c100880b28403008180a21605102a063001016a48410098a0012900a045030a0480080a920315021025058c409240041806520030d97408108ca40800896012300200454d04340062411c4d1220a0910f0d898011524548006410208291103013419a110113044001608802240840a063480040084cb090009d5d44a400200750100b020a44098280402c893219c4002000751a10a02a2410500272548125800306080082a88204305b6dc100010c000c120400c409149300020002d44080781604409025c08898d0a084809013b6480020804202000b6104b5e000b45082010a01610100a52b00ca06452020800302951453451821429000400684405ad220c9ba0044319422050102004141219841d04000811a0128104044e208640183010840048850100990840d8a0318801869acb4622a1000044805040212b0e4086821c2042280128024192218029140454484801a95042000232e01441c10040208920222a6302801538aa08682030400016c0640435470280a101881430180030908450580914b204243019e4858210a00a44b00804208641c8138106131218800850c0534035e010104820810602403c20c08810c980e66e082088a18811c1930328202e02003484b0000532c0060181a4859480080558300c0931d820110400000c11258828580300080126b24a29030247094230a0200d8cc31001a020020580284a200261800640940233038004c2089844102283000420180d0000b903b71004426482001405880e4c001211200d308ca640025a8060e406014d011855401a080014324244010c4012d0002008928c40080d40530478c02162a3888162008485264a3a0028800511001248c2c580ac22180a00ac209802001125a122001e090104148d09200dc1600e04002600a02242000e7040b0096828a4441a9aa89804012845067052c290130000015584200b00980440ac6300000a6a1451282092e00424a0114e340041a43c0c0a0810a1c1c1ac04000601483804a0718090010007c060c004218c00428050f121022145000382b44c48c160a0101488080411171001020189c91180fa0c00080089000147803482d1a400200712c3011102408060105048500448117d4418881416308c10250c1c2828c78100002008017a131231000404191881044224053434030469442490480b120200406a24908d0541842021000411014606878c2aa4453000104011b1a1004e0c84090de00201432008808560045e181b9004440420182e0a14600436a0037010ca2000844a2c1cf04028008448a030184085302c0402d14480c22000a7051150c000304148122a248140703055a00803518200142012308f40141400a1658014a0a04a320040f0515e09204ac0201120090808709300c02b0cc01402210f662042008c08804ba1008040021e4630804324027594180d1b040b40a0e800026c8280024700c80a020d105300cc0000130039088a115424344b80223104818208848220050248b290c800659910814a01500011a00c98484cc04b00c648600141013c400960c1b01000086150e6000a08c06014802c101b01166020908244c13118c00b00c803304008c920cb40880400020660a018015e9f001442669a108400308509140013028c888338118c910c011800583b28442856e8858000429880301030022801300101020c87a24c0043e51b08a200a002e1c0110802680a285d14018408100484208c025508ca1220180010529800431a100949109010444c42140750847800d89108d493ac541449822040000aa124020c20901424810c30c244d0883280804a00418b4482080860008993d8061bc8a2c02402005c00c11000184a42181a09022e8d0105201002364148d41140050040490140621411820846000800a1200f529c04c80460352814819808d0e30020c0903032a0846044c0401b00e55121008610180809100e10a3180b800053904881210a8002e300002406439819200140082030450134400411e0022ff01128080a01920204080154c1115001280e9d046650043504252088400900022103d901a12090a035004e0028e008b14010488c41201630041ab14cc0056200800110b1284240810041930c0504a00cc04c06402c1c29890080584620d0003f5020880102800104008501f22a440016000100280ca8358000620dd81c80e815801500ce03a08c084402348215c0104420030088102032860442640280e1149429544b0680e224418190112864504e200002090044a041d10c500512020880800ac2340c900f93910880802208014180012c6036630c1c103048990010408416010500611150d50ec7a01010124486420453240003c60011a0a0a0849410037410c82e2012481500060810805c00087102bd140002430c033c8611099057242a36ca01502012200620001284030200a260002d84a240b464820844000d341c08000a8404a2450200040805464128f581300002068c4020206f426612d843100400000000000000000000000000000000000),
      (149,59,5,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x2b44004a400402c064a40082096036000183482048030d84729000249c518000e634028820a4008601a061120144880c48288110bc78284410072426484000500080980022500d8738609604020891290050402488b190000002154d0a00890122542555084008204811440619888040810020d20a0208551bc048380683240011000432091728a901c0851a02000204400204d15f048302203140c9011a4922084201451044400180d4802300000a80d008ea046711221321418c603021160070548876b040009558004412041428c0021b222904b22244101a0a104c2481390090003e81240008711d940142a073200211060053830d03ca3082804196422c8302000088a3654d4001146968040a20200ea0061c00015080004a302310006660062a48102610450340a02400044a022886a001082f2c9540000208a1990005c28a20282040122178280101c1d0c1d098062008040238674a40408901321000c00940d4801800521100293c21200e20240042824130a044e600201602242198402122140a0957048020e1c3a081090120190820f0020018582033910a00900c4826040a3950660ab4000802481000a21c082e096a180200c30409050061411007a600280144581034002860120008aa0a4021160043219006400000a1093c16a04839000298284005a469808940b0800040428520f4c513a482002140900000911428082c49501c80868001b01c840122102104840480269d6090002600490b00988800c881a2a00a0209802602100202a404d701010421001087028584a2009c3090c0800c500600088c204220f044682d262a019100000c0350b100806a02062240383340a8613e04898020c40c24044a422004ec02098083404d18440011460087310414020011900b41603809603400b804c0380025002c10088084542400000420122204140902d25310690a410611006ac6a008c800d421290020a888418c031c12232900084078421809504258001019422020006412001314507042a48380013025990c63080a20c202a3200010b8028699007c34808a1608221804d001202d00181b403010821d4004124a0a0c21e1001c100c40318d81000ca16205a1365011440889002448280804a012c10149e110004546006a2488116102050c00b82022820a004001223060e41c900046040459862280102222820812811311607809010068015054040a908870c100a506a0854a00200b10908c2092124028200004f928343d1128080000014045a070030c2003210279403214801a0c0021981784402398a10002160028c5005d910238704446c500413b21922d0340000000010380047cdc2911428290cc3a10c400008a828500028030046d00285002d00090a080c09584081c404401203000a600864600014c401a9b628a600a48034a0800472088891281c1508d44009004529186182004408c50b00041c049045d920734202838002255d04062c9a2040085020164050164628c4c9100908100014110d444408558de48800c00041c102e58442ae0d0480cc0c05110103820295544221b1480221c00004084502180888430a40802040410a010a108319925b02299412918019000813585a0203808057028180282400240a2048930081030102120500c8629a4488033c21396012001886820145006c31005200076302091c881c2d5814824684103440000010c81895cf280400020024b0a7000838100402500a4a40100009400c090119102189182d003430a04a095442020000a14094101940a086545005428023432a02080300005615a01350c80047c06114c9000132024240a68268a20103025584000e580548072200181b33020c0567008042678088800c816209d8000804013001860072503044c11888160d03421270043084020682940814a0b020108610072421605834088c41910645270030c006401008000dc8234098008880f121008073501820666c0c00227009500d380010d5206040228b20b281212026400049944301f10009856402d43500006008202a616200a15405153082814c0414814280002021154829028616005a0c48c2044c40481801480004012928052010040e0800728692002000100a79d48c0184000001160410b120940d5a1c089c48206370002500461b00514020b08c0024034e421e6208912ca3098050242040604080648902281200120a00c0a0750080e0202d0d6408004c00c42414ca206d24cc60842840284101020081286508880c205108100001c2200946c2211554a000e040445018198090583aa110d3a041c10001800893d8d5081111584414000408480449918a313405013402050801022c9a30105d522000e0a02167024dd104901c1000685188110020c30c4a510048011588541c0a4488882710008296009280328a36cac011940003130803280060a4011011c0810d4818082848005a0050a005b100600a00050a0a8800011842e1984a0a144481d9f1000e04000000001605a24c26e410051b111070e2044dd00518a00342000428ce20110f40cc200182c009426014f2042600218600706d101400000080a445e160a4f9000020a01240482188484680200295082b0528041870884a9101505400b0040480f03446440a40820a2220400a230cd10103100049c138306224001002820a2020e80185020434408922b003151000441c94041a40290080a09120048881144053642d02342980040d8c60118041c0043c21828292490015c208406016c0c005a024005900c2208302880961f004cb0a00e84000262a02182280863184cd2064000e092a107051464002413000302214c04000d2105480c210f0108004a6224146018c1088a82004a421580098802b1ab00447041284b046525a04814102224021000001215108088041a0052000e01900e801603480e03416804c400201410467080314400110c59016000c8201b90022129101218118200c8903e430e81660e012230202b008046856018000044c00a325a0b1107822102188800300518008184871c802290d0a070840042104040759012a02004203200c8202802a2c08980088c80684900320004835cb20090109042042240109c06c000b0809c05491a080a14448000048142002092e441978250a101000086814880cb12d0010a0ca0804e0902b41e48428000013004c26100344201282a880024030a0016040d11400a0032f0044143005048106180200c2b483a081c2280040820080016a833054e281032091804802844e60a0d0c00200782084c0240484082e1c3820090354828142242010cc21220340200339102864320a10012023802421e4a004425000c00958148018004264048810129730e20100802300c854185c1c0400a0f422401020a0228a1d0004cc688200001549a7a084002b08a202910001202816051043204092a300333000462062900008440001c3002b8020228100b4b14400159536288800020609a2134c100a08629e05860e500304420026702a14014dc4708001240be0004804e40921904282c04112226904a226c20018a14102411000d54800106b7089507003442060318c14264224473102b880580a8000062009580c40111045140210822492c40498146022060905d45902001102000202c5081c04a8a744826110044001260b00e0901ec5508202825820040810088cc30114409020801085552152240488028595420000004c688920105004a4488201034830e70d80522000c80800500010932127004010a0f1e84408a0918089140244302c03080128208a016338000c51c920004a710d86009020d60c0003603482080129301a010012900116a13d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-4015) 1152 3124 74976 256 classes (39,32) 1561 1560 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4177Form9

namespace FusedCofactor4177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5614721046) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4177^2) : False := by
  apply PowerfulCofactorCharts.exclude 4177 5614721046 65 [(-4015,1152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4177Form9.verified
end FusedCofactor4177

namespace FusedCofactor4201Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5593316311 (-1001) 4080 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 5593316311 3118 74832 (-1001) 4080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1001) 4080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1001) 4080 3118 74832 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4201Form40

namespace FusedCofactor4201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5593316311) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4201^2) : False := by
  apply PowerfulCofactorCharts.exclude 4201 5593316311 65 [(-1001,4080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4201Form40.verified
end FusedCofactor4201

namespace FusedCofactor4217Form11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5579159367 (-3975) 1408 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 5579159367 3114 74736 (-3975) 1408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3975) 1408 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3975) 1408 3114 74736 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4217Form11

namespace FusedCofactor4217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5579159367) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4217^2) : False := by
  apply PowerfulCofactorCharts.exclude 4217 5579159367 65 [(-3975,1408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4217Form11.verified
end FusedCofactor4217

namespace FusedCofactor4241Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5558090997 (-4209) 520 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 5558090997 3108 74592 (-4209) 520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4209) 520 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x64401050019101122ab04061008c68cc8460c4000040201120900014e0801052061400b04010280882bc21b880082c2c0004d0281ec1022581230224240360230040111248708016a0984170801a0a0ac700851089300108847d008140ac804ec5110015903910c0000a7400871000a10a22000812854d801100000a411010310048e784980094c05804600482862c001020881200141b060000a0580e0020481600208301ea0b80831a0040724e66090221030880051411068088010803320240c86401804400200a28a000090a9150642a0080001014378831080c06802021a90130b67142048671110917820400839dd012405a08315824035c848121100428208001007008c5880a028c81598018a50491224470ca20a1d00c9a61010192d20a10009a852651420010681840082424c1c21d01884029083455a20d84425a022050733c4036c204000000a840518140400204aca00c42a988108420c4030802185200699001022011b4020126885119840ac32100004006100019517056b402501004141601381248103018958a1281c444604b172794601430001330012020b01050250203e8a048901800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4209) 520 3108 74592 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4241Form4

namespace FusedCofactor4241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5558090997) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4241^2) : False := by
  apply PowerfulCofactorCharts.exclude 4241 5558090997 66 [(-4209,520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4241Form4.verified
end FusedCofactor4241

namespace FusedCofactor4273Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5530306981 (-2225) 3648 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 5530306981 3100 74400 (-2225) 3648 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2225) 3648 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,7,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2225) 3648 3100 74400 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4273Form32

namespace FusedCofactor4273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5530306981) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4273^2) : False := by
  apply PowerfulCofactorCharts.exclude 4273 5530306981 66 [(-2225,3648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4273Form32.verified
end FusedCofactor4273

namespace FusedCofactor4289Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5516544641 (-4161) 1040 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 5516544641 3096 74304 (-4161) 1040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4161) 1040 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,7,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,6,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x120201400690224cf81012831004191c2800200a03419100304c2c0250237010222004080b40a4d310005c80c0160804f00501810017511842a083001246418200584448aa42118808d070602288e40240402313040412b002424705a3042102100402458cb0252504d084001082438e07400800a804251010840108382d4c90a880402d10000ad09010ac101121118000e023821042116cc80200481021a7120022084246689041611088280098106b4449804a9008121104461a0302006090c020011d88054054c00003211840ca8120c01943001160044280a98f08118324800388281a880868000c270d84d102158124038302404112019b84010016989604201c020aa40902100a604424800520bd0a01a089067000e006290c44484b02c0a14c3206901010210f210410800c74200229505221529019159880200135c600c1900281410a0042251002c4822320420104a83814196b2440002822c810005904268c0408102015141805c50582004b01c10234800038988d42001849a0840e002280448950451423d0601420224e1020100257c0450024c20e0568082190800608a415002601d4850446000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x101028000280411020920809882e10030c0100010100608000000e08010202000204101400581180042892060706e22034428028000804a12a31400b00400200d000240140209f4202400702308424a34005400880020000449002040004010821021140000024400022801410808000210440011142000100280900803d24618022008113160052602802804001040052000010480002120005a2e8888018401020200110028081121006501314194102210410876208000000102806050021480314191e0000006058200000c0182461454880c00c268205480840c5d20800181242114421240c000825d18108095020b2180180895143120c008000020d030000083c4c146009420010300a040000000a237084104220414c1464053004244000a00440020204050c00888ba2d00004200009040000250010400100a00a0b2500346440802200c3125e00804808004000214440011042000080841400a2000112000001442042084010001020049100002000890150016292108620700120217c820100120005802001026801462a429008000a00a1160223b07030248a1000c409001404102000202040083800000083004040004018600c3a08c8082482040100a0000a040403713e6940a59f23a),
      (67,7,6,3,0x359c281ba27ebc653,0x442140892200010004e80c0a8c6601e8c032e500e20096b0e280d0007008010800988a8248194e4cb100280910008918000456820b48c1100576404cb227530d4a28008000415111200204080000215400024925c0cd35400dc80308c2822110036b9d064822e9593890022e4000010429a1000062080040200206930081024000019890060041801104030064000a092030de5580478001201f0200001402710e07a04d610500c00904c402000408600204400048040e0920800a901200408200c001c104000461000a1094120104000801480020084c41002280457200740b23d210383da3a42a012888015720004100000af852300e5000a64c14ab420041a6224ea24c021a459c8581d01001030a000528103239484c800086b870000a000030c0a1a00184020480c0a00080804028308a000c00079929042562a1910c4a100100002008a40700200a00208281430f990c5440608485827801b60052b1620b0122e0e88e6814909118c6a4c59241009139411496a29512380b0690d18341861920c20800000006213a20658540e24561031108100008202427901446b920028d111150c849c63690284b00c287aa01a119960e3b6600402471120044204004a8000c0200010104a024c084c040008422080a01002438c2864e86259810d224c687b904008150008021140084a003600008044240085e80299a74c1400a480020044803c00006c48ab4000e5e128004500462014014010404201100401818170a5c4708c2a020a4a63d7e45d81439ac),
      (71,37,6,3,0x1164729716b1d977f,0x2082880510852085080842048864060089011040a020a808187004a08401a04003060c0001009106c060544802321003000e40a840603080e0168b018680018440042900a016d0408100548015650000a28000b0008c909254002600266e261022000042f0c0122200d116c000c648a020229809e20278040a05e20011280081043513008022081403210008a389a3022848238204431201000c88b08801110024026040220401ae000442468208020c708256c0004898363801b1a2a020e1480020628070405488710e2100000820212045528d0c0481404008450c0a12136500200025234b14104728307000010000841760408ae17400023054800028524808009038cc082804021610a011a0808d453028204840040213202a44305200442402e16e04346a502040c4812c19908056046204810e1268021200000d0c0c0031388905200001300020610080414a23a112306c26210218448020020101204381ec001415d4178080a89006024b116da02a0001018201042140049d40b458964044402040a410501403c08220084a4600a95803a0211906100290d003238348482000808c886202c8000591000192c13004050201848813800320430322811901400ed010401071c930288268a2041420d5038a084811a8100101504c0050519504825128841280020623a019f9c00102401002804048609e0000625089318600024062056489013044620200261000d40525084560800e24405460b3401206c880983c402020241a0635c83409040060092c21002221814128101620e8452a0120d00132e008a3a1110c5290800909e18401805381c6411822c0086208b214b100464894b4300482011942a7ee9b8d68e94e26880),
      (73,35,6,3,0x1eb22c742790b8d135f,0x1300238314a307100336342800b81d00142c6913f00608041803f2245a9c401108802395a2e0c382294a51070c1c04841f54002af82120886258c38c70c6918402471105606a088e2429100142db6d0a00225370894815a812910ec0fc1166012019a20fc0006322ea05744c6002700c83d430af04c03881a85290e7094a158142585262c0d192869080b260560606a064d032c885052b5282844d29a68c022004403165990891e0261901e24426365409230c4902a6c580332c4c48c8d3300621554a0e247052aa843424130d002c32090b4088a8d09690b15110310481948cc4a60482385622a9418295446a10a314834120b04a3145a807198264198e015848562266319911a84842984f086610f21942381410b4e1cb420a072001b63050a0c6d800694a6926201192594a4c996301224480c69930704808752b840483850590d1016808b09a0a82c86880b404584d050e09010ea570809070e4cb180912240634c99294d24c402324b2949000db182850636c00370282169c39684140e214c27843308790ca1090ac44cc6332235090d4038cc1320cc700ac146290682416094628c2b1154a0c14aa2350a209032919894c0904604454684b4858a88816848261a005864121690aaa50712382955423006658989191a6600d1b2a0491862481536221123c04c3203c4884cd3460110022018b2ce5910a0a56a505089a4059302b0303503268184b0a4c581a3250d2140d429487384a50ac08e01907a8615e0980700031917502ba2630011f822cc024033441f81b844a40ad4094887612200285b6da140044a1238882b035044712110c4b18718e18d230802420faa00157c10905c187045294a20e18382d4e2008844011cad1227e00c10083007e44b1a14005c0e800a1636600470629460e20067eb22c742790b8d135e),
      (79,28,6,3,0x130b409e755186fd2f37,0x104404308880120410099001092001805804060e2cc84244a9185221450010008a10049040a002b41322040241080c8014804f058c212049818c44114490e4ba2852402282021800800624401022298011020838008019459008125042c2010008c3000812519002201060480401875a011e0780c0904811b820000024160280c2118924900561265460422e82a454586044a20020c0940008042020234a480804081050960777a6000210100a48848a5c004013500000c4320f0000040810411203806d0040e200180810005881211024001841b014920000c14128700403000a00142000be015394420810975800101112e1418200200030945ca04022000280618a2084988690009da0c8b01c24b0c984b00080a20148a6d40f4251020240e54480c661211101310086051c88080148080085200431002028862097b802810a92214910808c020ca001a8acaa30a1200f04e98026020c115c820200c212209a8004400702058b88194110b03b8080387112a800000000640146d42114b0542440012a0400b2890010905a843885000a2285306c0540408a0214082408180233d841646929032000004982082014010016d08420501080135001220839001046215000098025e70090341080bb2280088080245740081318fc80400214c021700290c03408800a1020101030450190040c016430840018800070241101152640012d22a602b240090901c340b60c4040060b8e3400240a88088408d8006007860e50823d0041065010c3a1448080ca4080978442e880318c0c4165111006103010286b85938ae1a00d6119090c000d2856811985001726a4440210020401488310170403421023d60ec119014000042110620201a070120200811200850886908119747408824c0812044610e8a0a8100800083020270222c227246802201c041019e26d0911024d4060a0057003854c1c8a844164e080061078a5460420420a62000500c09043b38080911200100010000b58804809162c542e0132041b04a6a00930e876220400005401501010140c3709385094880520094982281189c53180c6cf4bf618aae7902d0c8),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x4108401c8029040010082c090fa008110222b21e98960101000604140880020050402498800d02001000ac2da234c2b84043100ca242182603800edb28c4801104000408b41108c00f8b3c020001623a420172102010c80a400102000380c0007120220c220008000c8808840700000070044201029411000404001280228278c682789308046c0a4861c10e290a04ca78c004a3836240c745b080b200000800905c2488100940600810400040000a8b162bc48a4469880912101a11002a2c3b730b112121a848436d41388481099220040042108119014482015cc2012218d8b0128c5090208a201040d002044006cb21020b009a6441640e4000b020010400750440008008027400090824018050100210c0200010026ca0400240463400108400029e0900402001000118002806240004004080169000b15042080480208400011517480141106573700700020240236e00000210005ba2310838984854d80a81460a6003024b4cb4d186001880080100040a2a10010202404c0400628100214c0809400a01a00000052242c18820403c95b39000c88110c40a00400048040900c212200030a02022000a181f428615ac81390831b4d16010861084ed4408002b3001800100208548344864602881292a6e67001c481120235363a0f010304c24309544c0f1901808018080042092028428908980040000520011100170788006651430ba698400200480820802a24000ca8c454881618c2a4738c051c02de2463a02801450e842862f340d403006d4ab089782500c906488182042e9870210e362089a8e521405d06824c0ea086f2028162009136a019c19892011044201020040103a8a20440a84dc050b06b200102e0400040414002a17098c4c0b42720f1000c000c10150080802940800030c04442000400c02c0ec00041409002040010205045642bc01b8910505882a200048021de94c0f75181000028613008202200010028080302103288081024402841042040380004202d0c82da2ca904044b058354a0941a1119040be9411606847144214ec884084560d1e911404a82c3c052410400810239000006d0c6c124c18a0424c88380000018081022053040840a4a220100002005808208ea0086ddc090c0034716dc18a48b285a0421082008415200010060120981cba8043c473100500642800000000000000000000),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0x418082800a80120232448a0400d200120392080831325518a880200a4583e0105802a482003441200280c3821203448060510980001882464c48f013ba10008108a0145186828c02281a055500608311041221002803e40601200009c208802248014b06c120a144041000a520064800285c80480140820802ea058414043015c02063515190a94c800c20061b602892262440f20518899894000b0449510411030cd399000c101003604042ae08410b0040824224100c00614a42010a410202082010548922901a2180126209b0122319690114004122198244040a0c204216049860410014c20010a088013006543000063a2201e1285c00a50448c1801910ac5006004e028c81c880e45909304080040023864404401b10e69e10022034830220605090d3ac39390040042521a4a4209d41000462d000ad4005678140d4014481242c38c6e0e08400406801c20855259188000199e4408a2a402009458026800409115048a60384c104500c118c100b0489230c024000942244d411409040192a0d2a048408c821208302308100a252055a4525ca10165200010100d20202c1a58b209051c08000c083803e12401051824c08000c0063012852500887e1002025a80031a16640810045882c125005008422190c6800017900e43085d002901000004b42a2070644011307022a16900000404a005d08613804f40000b184c2210805005241a08d10040813342c6000ad2020043f08805250a4063001800081920c50401243e00e081800081c5048268d2c1a020258040400025340429d2512d50252280408620608242098810902a582a4c010481441591221480012018624890680418c41805104190e032890544481000b200d14802012a288113ccc00008c4d2550821c00b0100108383b18e1a12409140158140f350015a8005a31000415c821292c2521001004e4e1ae5848503022060960220043cb3846c01101130e20010008106484d138089c098a0390030051a844c00c1891052801d0a43c0222e300006153006400882840021940041030c903421021828101120cc22410014404b4c622406c8232400c22c04a24895040208202041284021294300180412212081006841083aa1010360040418004ce5986044104549106800148cc88c5027811232248a036c30021800994a84c545630201d406101410d02ba00820814009009d0a000930025280041011428241b069400922008821c80002403013e00a004224104460830055502c0a2018a0b0c51402884080042ee407891931208c0000c845030091602420e180a0024116002092a00d0403e0d12802008a8c552646080824e02400258010289126202400a800a080c100000000000000000000000),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0x28c0001182b562084000568888b12142008000040588b3128025082106520821941308010101011484108e4212282908b29d351e0000388900b64524310200304e0980182c025044032385e87921a06c050031310602a480240824264122480600ea0419008e075000e00018013e13074c14462df080882084444150320310240888a0880a14040a1022801420c9508184c81d97800430320106be63202014b29500cd51007d0c380d4209008a2536111b54542174a0d020b190492020924001a001101715f81906005e85a58080a9d9100042a50400010b500051455160248aed40a0b0e090a437daac16005643402442409250f01800b6340452fc68404060c042064602341202140624907d027046dc0054260849900cc0204283188c02101b0090809081121b122521010604016920054d04f72aa0a0683400000f686980000d2087a0100098080441be9906c42a0143cc007954dc04220298a8ba4e0848180b2c88818990304cbcd20ac2500441120680980681103001640218219405040a6104050840852862001851880009c0a404008ef604cf758a050600418180123800039240166c00891185450404080228c81111208e0ea61e4944a00582861222e68cc04664067802b0430942403a0837b6133307d220000198e0947dc51131c08470800f0ef54d801032200c0a2d04812c904481dc22af80a20194500000850472ac5354208a0000402078814820403008d040f15418a11639102200632671a89ac10400ddc420b05600c25b014d006901800481248824218e0203c1402018004a390016034004e29000c020141e02038c2120892409000c04b0059406d218035068211dd801041ac8ac732630022044e34428c154781058806010209408f02010000288215651aa7105080000514c02280faa21dc091049a40905a281802260400d957b87800871081c64451df14838cc0000225f0666436f6082e0121486106a00f3013310198b3a22430a0d00291493c32b838824444098a200810105150c448801b340124e0000e2400c0c100305028d7799037b880101281c80008c50c00230a50810850104328105014c20c201340060440b00c80b02441100521a8259e990604c8c0889a680c0908392e8a8ca022101d954f0019e1402a11b04cbec110080c800402f082580000cb0b780000160b0282aa77905950024b401030404252246c2440848084806c0420188c60a102019804c9083215001db107205f0492301420241620313021018301010b1fa5101636800c07852481211201613500341aadf61284838682815ba8920345514500056840001052a100044dca8080d2d0bd00304c0fd474044002c0012482024904c6820582974215156c44365228804821580e185f0045598054a6940202633eb04026061000f4dc0990c08549821400a2042810142808828888120460260541111082088087da31141970643e400c000380057038804c102b8030092241321208120092a030464600501b02c24f0bd0e2601105201a0c00c8390600204612513680488e00003c565ca6884a0a24213884109440404040086414c208253042085200a46688d0100000802142468888b50001082356a0c400018a00000000000000000000000000),
      (101,40,5,2,0x1391b7f0d30552a832c3fb6273,0x8a1312023208409c04c11000944a84502330050e0148c0021278c080105a100218d21203006104002494219940844001c2153a4a050280200304142063a005a8141480152d0002086460210d10044404910812121a46a428036000d1148c048a0141205248008b980900603da812800a00100c02004080b26448052636c20030bd414042800503c02820584e54000d5aa09105081022010496c40800044110aa41808145122806509514023000429810184254a21a085000088a1c344201c0082a7000830009a02ca04b28004444c428885608d0040210535c940000525890008a201a601408800a0c9c083002020ccc55a6804326060181004050202088001031c810930fc10108034430020a6012b04183a01800480984c049c178002400112a04442404220008584a0090e8491630823882640181a4000000755d083004151522011153410101004824b01950000055a8e801a06041225a028128104a03509041283a0111014134012560402c0cba039004402010251202803b4c802082c06000220c0d5080c9201e405c1820a00289210640c500a580000c4248c018140b1b409240940481090225a044484e0d80b012400840b04924820011118118161204044d80541030248650040020200bb920c481065c80004688982214c7101005b0488e00500da0ba04000208300318230443a0320224808b00043c180701870230808b22008842444b9014881600220450891000138040c0529102c832032400000a0a0541020c0455f1e2425108080208181866902528098c6018000a16a60200880a82e0c004200814c0086026a823a0d021408d4e084bc1c0809020000208430e0514152100500162906200602940ce808708811320026440887080b9814a03002300a340050042541450386108202002048081c1e908395881420482e20ab203080194080210018ba0a808802032b428000c0318880a5204b30c0c08200808452323c7d510182041502828000002602609a044a5018100e40004c88510220034089404e911210880226880862070c0700c1e1000688092202602e110620c6006082000102e82d80500388906d004047194220c88b100009d300091824ee80202001005309206041500d9101024340c40c4441020924906810801240680d839091102d220484090148124816868140c018921180000d28051a1304248a002820c1d013c02488085581822000301a08200996e00a024520402011004e02e985a0103524016414044402e0a4104856029040a40a02d22410302c00b8ad50000054c06920900404041654440225454100608595700000012c0c013208e208634490b8480290d080022101211102a440012000f41c90190c809000c02e0c106a4032820061160084041f8648409c6040008820205010040c030326100b2d51998202006081c982800881403ac022880048d250000149d65002010058835088a119111000a69029a02c8006080072a0801c121161c28880005082c22952104040ca1000620145485300a24514080c12a844110000811b49240220408504482ad580015390d020a01e05000a101415e860021b63250091326808100201800002800a40ade0300480ce880292502414028901894458003600a12b12c2424084490111004504203130820005a540094140ad002e3021410600200a050292e5421c00110814cc21492001053006024258c20042d0400818f2420018940385006620510a910800441901c81082620246428ac6e480f2cfaad57cd3c049d8c),
      (103,88,5,2,0x16380e9115bd964257768fe397,0x48606718a4805043204140004090481682141d01c84410400811208c208924c01140305f20420041a830480914c00c011021519188066938402201624412009401848840528408eac304185200482004028c328822f0940880082810016c400580904200c981b1128640c000840d1378100001630140ca021c1c41874010208c0201d8aaaa0280c02801114160002b623842c01800b10cc2100044202140c071b5a202409001403042062a803088046070050460004801404a1c90062225202720046081080201147830a000b3c0001804044c5040840271a003d92984c29eb000d0000000409a010100a58882809c12104921042d00a11a8850448006017029501090692010c906060a02934100ac0003714044c4c4cc008e4000085230421581c50c06c402000000046794842d681204d000014864043091040624243062130800b2060006091020d0001589451068cc430604226280010310582500180e001e844448800d0a404a0ad00043c09004504085484100001a420203188210460bd2410a055429240344860904412810881ab402c0230040002682a9014100000848846c1404811434d000200940021a80b2105013a8b012120569ca00924d2510400089844140105004415c4520a2004941901a41b10892902800848221a8018200c41960c240844802282121000b12454002aaa280587100004e0101cec042318890102482210486818f8000820281c3004b0036410620838850c10030c808619403180a08c90421848c780828280515213a08101050103803820c0912f10601080c1208c039040f2818040311400150000100224d0381152285170606200082101c3dc110401004d93424908a602068950009008225121c120812850a430182902014009802c1c0a081140e0e99000062452c8014000088b420c9098084a4a480043411020128584f080a16605050108502948018a4062401a5a5c828280202400c6000190808216000542880235c40190aff1886000401c0000801598044084cd1080020188d7008418020032815445408188642030300200200814c1a0422ac820d01c00ca98a10240510300064491208640a1131900c49049220059021410882181000c4871b22a0004048014445120a2452222485006a110558010248a922080114c338018800082000c09842c8389300641092006003e121a2129040002286008049900082a62166c1106b092400084439804b348020830c29860891944950440020644031001fd82011014b80000c494098b8091882012213000018a2481232a04888096140092120619221c102214410214d2102400052180581110100b1170372248b44680209402408087010034a188c8033a0044098016225008cc80401062322220265010cb040cca6611024021338000082803f290008020290f420218001d041600022911100107ae04281102eb0400404210210423440a9440292008935c01900440a350007002012e52008853c1081001690409041c4d1810a440819104480724020683481491200a5096040403a4003802a8507c0519002d215c2a240244084408019811001208000c11540c431510571c32a85c00a054084205028418300ad40411600988a29420540000040580007c18098005504c8814190a48200340204017850a0700080888302200c849ad10a054a00701878180818848100338d4004808008400481000978a5d3d8e0010ab61000038960401838008c90410060c4142006021cc0c04262228805a00c4c404210538c03d001a402608106401188440155a0c22010188800302a884d00c9402a047a21f0804400400b16380e9115bd964257768fe396),
      (107,29,5,2,0x27816ea9821633397be6a897e1b,0x2524ca0407201000d08133851641c0c0106004982440d008130104000ac84540a442ec02184005708042003a0123201ccb429106120090116c0400d30400c1e280502c0d0401260180b40406421020400a6328094202c54028820080245409002409d1024022110c40c2020862000584030228244334572590441ca9801861054104cc0020a4029408894442889581048a0a10826108060c4c0c40001292972a400142537050c808428115105266123181c008a4890a88a00181080b0000693122885801078640000420b882804641044a348442c83210018049375804c00003430082c252010b43000544822001038000640100488601827c2003304bbaa6e80020700900000207408908a008420a04c1290a8a200022151969003200040009018c01804752442023e2101408500ae3400243141d60c00a910140200980460043a0c46088a0415b6000c103004400602a424472e0602200c21200291803020244ec180144165020502040c05818211084150034928930169980220362040800214067416010109d00f4001a4022aa212c03005148f00a012240100998208509630002801c892e000860005888604200382851c2100382a20e437023d6080221c0080040240b892845d004648380a4148a0280100032042a1e84031a06324020ca00410d81008819730120cc104ac141084018d8424a8014186801068c0020c0053154040815142b0581b2c12a804140410008e11108e84480dc800a84010205806a427480c818310c0291017808017441f0000044a008001405b8c219086494038420842878504d2128004204c00a1f48411211002094820100a64180548040013008b44c018197408099d8c09000308a0510010024700ac030219a022b00a83067b4a00426008050504d1020149600000e80c04804212c03108d58180c825822d100036201200c020e09028a0e880240090f0600b8036541810620a600342200501a446a2468080410084208234a0309054415830184290444808500a00034099c0041001624950087900c30210006c042402d010140a6de26821c00a8a03082544052040202201010e460000b480511d00132022ea0805a758a00080080408080813080100427d4ac880403210c68c0824b68c0126604004090901a22a120000a0414280a10471850204083804210402c3619b44850263201c180044004818848880648129106820148000011981a410d1842081d0026a000804545044441003a42854822880888093880008a8d2042c3800010802ba5800a41080092280020b040e948840d10000a94031440108084192423641051c0c81a4105883224000401005915169063800050000038241103140010260619245400300944010d298020640862d4c82421021044002a05b245c44208a423202244041034b04fa00200001e6008220200248dc12600862e04000c0106404a00015088581c8c120d0d123292100118b910300204802801c231021736130409902008010d1421881047002785090822080009c3a3488708824010050420681410d08004042c10ac05020e128001890198486042011a6608090cc08118061091452f00714094420d00d00000786c6152012320125101900721501001024c022642131482a32073828020248508c08407080104a1268a3082003000f07280903950602906020090c0013188be8300c140081000240e1c4433648004091040804c1c850462200224288e82388004200226a2020020508007049020a100314023cc20414100028197a10910080413514220010881ef10380010600280600a40023022611000b81310621604b002065c80228c292a00409040d714d044a29100010803144ba6600111210a41c44028a881204814000905d00400a9392410ca5a4102820508100229402170810e082200c428011a04288c1090988206350a83820449432c1104020421040940804431406284824232000000000000000000000000000),
      (109,25,5,2,0x1752639f4e85b003685cbe7192bb,0x40488880209a62421c0640c48021120cba0208205112c6661021218040522550290b10380a100024a830410002b04025930c808409961042cdc2014800c082d1002801a01215211380042c222b20e03048c80d94402ac050204404c060862823004120c104129104619605542e0083044600045300a028153c6181521d2400321120750026941058960103458108c4260099902392152809080840111082c06816128680221c6c110172a064c00810505bc170803894063520ea094088040f084440008260ec124040c83048030114e1809942003b4030220080010485028e698080a2a4248e40b0210089a10514ac011111819f1288b080400e24698b406e85048015c0000252080c14d105624740009809002c33210508401a00a8a0820085612b9101140048204a403a0000104498ab6206a018a24b83406a00d88412205050710e1002e09b38180424480021a018e028a4110418044290a90e001111d2210044002080028418f03694016045c80000a28184cb440062490a5300008c300448c0400000c20262c51b4801307112a80735100c0d2186800a0460628001011006902270595134238c41002821206930004b16a20784cc044810a003d8d4061204511310180055220842c200024a5c0100408002c45f2c01380d0021501128a020063230046208107a0840f00a58026a2a4122081000e68d1e0c4004409000b406a34821840200000a89a01565014c2d0185ca7202406171058920c4406826184221618c04968926ac812082842012c08051d9012a82810009790611c034aa9a040009c630a0600022002858c512000a2240b0039c4178249110290940cd04e40021108802a048081a0a1800a28c02200062f14a030011450202406650143c3b4040b426081031060248013e1208888061028900c32400d02003750340c1c040150028010413df0d448cb0191422540a00d61100418a3610000825180520314c48a86686f8488402881404057d09208401db00408e007880414e84b2520e023e2038252690b941008f003881006dc01082485f50101408a010890fb0b30a89194602500c520800043628c100443580281522144c069891587de410400a00540101c18164576002058012618048a043008888243e40092030460408321681006e1e14053301202051440060294fa300022018a2800c282c080902a00884420013905981484a0444900f411ce0068122280024518d0a10220003028631c800102caa960144304f480040a0aa404dc50081a40210a082409ab248b49018c342210c320b01118248d0474301202729d0c05a1940535402c8a800002810c20962b0168004811001183c18b380040822412a2b200d280783082f0408231006263002028a44054200580e401a7d11a0008100401d29200021a1082255000c046441102430158de0028409101990f022b46900064b02420a004118e217454d072204b004404000a303102000b0c258180456700aa4470640496c51a32021800001018910061880006528492300116990c0a2800009d1034014b6078c10a000820011004225c44400384a84a1100c1044128a038c02c2000912100c0e4c83a004384705050224108d802b0160e9228c02b0236a8c910400082e0129020900144044ea43508020828a802c01085042661a00480c80017123504594180825200001c4009050bb0168cb123801008688a47cc0c444401a945042c880420681389212a28080cb38a050904020802206016e00214c80c39440600906098101241b83208001110870100881482b825630148e008741ed050408019302a740441b1c2202b0a4340b01a08444010808480a4424e204cc8032118840d16040348d0414b2005702442600125c2544c31e540a0280651000311060801a155034c31044a41041824100630a3083019011020501aa0114d801890603826a221a1000e442542442c00a0045a08180094021d9a10434c810809864d20106a00041060a920004280e04684a05522501004242043331a4450208202e982446009181301c21232c820088890108ad9c60b17a4ffc97a3418e6d44),
      (113,73,5,2,0x1a75e89ae2121f33e1211d645eb97,0x3a81450041240006a00800608e0c015b3200442440000e00612e00282b108374a25e4000008201828220c000447b41410a00862e0104062002c814082a534030000618c401897111404030034544b10324570600282a018881830a0860281200a1304000200a062e0551c408440a4211008048063a32140980020029cc0002811410004e00b029190441e4208b90030030800ac10472208090c04a8862c0c402860809ca800b44044624401102401083001c1894412423800b110220509210007201c291081534000940cc0209c0858123100000a80801200819002709170084c4408118005283e1141012000530a68db000041200050371a9690044001208430033c23008318c0078a0110c5220c0e480480800ae1d02003162a2028002023a3601a1070819a00c70480a8342002140308028111c2260654a00268420460208004424fa2c30ad23340014268809100d081a0312a486101a10002620106d0020800404a800e060890c0082481203e0508260831800a3432050940212c0c000114ac24001a90224c0906100d22408a2cc400818da022c06700014e9442008a010c6029494000100100980a9c90241009087008004c050131a8030808ac1002018285848010213184264611826c41404100903108040d2000004499281770a606ca248082c0c29440c86c0a44011215bc0a2208a24804108080004408345546a00002001b8440904429acc1290a42940000be1760101c080380c50a0a22c220080800c650191912c41232a14a89506100006908a12238a00610484c04004042440215c5001a201900a802100a1a351016d0a8903184c014081c62040a2c124a440069020111221448180a803024e01a2800282200e9bc801220868309a050644310000090d120c2ba2062a501825010d048100d81490a6821621601134c181416c802000e60106014460c028c03600284452141008424b130410850a68805102402000089001a480104170444a80704820002c00043112082015820502ba1049401008044040008c21893245438c4292010d803089405200823901680040000b83c144a64240032ca43e20800202486c1134810e00800078f000080384096441b09202000822e129a600121329141e0e80001000b404e20802501488600d84024a11ce1512648c2188001011008040149042ea05020d40208244610001a0002090700a9110741040092c004880002012045008b2850841064692108041425110a0036018a018311401040338002009b4140c1964403423420b284940d8040905840520c052a3022ea182458480000461130502c860b08224009ecb80220a000a2c23920600a80c0914224440204b000129241a2810231c08140190c6048a85b404562c2804200a804c022c0451d420112101001019090430028c2242884b0000430548a942a62411a44c4c05318008080221a228285180e0081c0403743e800014a1284a419aca11048110ec00200002b155360811000080841009228822281ec4244011281b098114a181a0809229b03287740a4c910000025810084604804101411b20c4313210c642060090d0a0c020041a8808600ac640501900080708480412049ca80c8040040001494a03184028802114b900007301a202d8c080119a28812278043048192204ac00121a944000081a4201485026162800c6083208583e02409208018488303800a90100082005b04023200042c043092a4402c0858044808b2140016625a861a2f9211000820310210b20029530b221c440a00860142002160a809031802cc087042c0362e202000a022a34600205c3a80080900938182251844028f0018c6080621e6006108a40011004b4ac76050002410000698b286500024041443e0a5000c40a1119080744872004c080240080a8000046240d081c8201981480016540844a1c027000424850220446800e21241148c1c00608401204401103110116800a9c80830a01181a309a901848082271041a80086006004688213c1104c4a06803900041440e00019ca002000c814262e30090080442128110811c5503a3028020001064280240a03082860c088c02a02003075126046915160060101444748c0118c30000601652a081409a2023010403a30802841416f1100008220a0c0208000013d229760846a8a003a4300380001121100266d40183883000802b0001241005140ae1a75e89ae2121f33e1211d645eb96),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0x1000db041841b8095401800102c22a0489880000f14500108142380347620049124c24802b4d00a03040170e04004c006041c84202a00002dd0b9a13000009210009403000208527976390020919120103841850049ac02a044d10510828440944d12000101068008870016448d370023ca89023f0e210868004440000208228000120403c802b1494070e850504060ba08a8a43b0800502002084a0c093062241529242131008110a34802801009223000d483881c01980803043645808082844802b120c8c14400c00020750b0404130305b8104008a08092029829ec00020b2054841c02620984b4008201941200e2550444849080405550056042102026042580920200254001302144013fe84c82088000b842a30088558c008044d0212000346401044911518b90140241c804744004244604c32056d006082800109f8502a000a021c421020d01400867404849023138c61041224010581002094a10181869009000921489184502360a4a405200002d118428f4848a15020000a318298208004701086802810c81234c80c40103840000447010e88d062d008a0044b08500b0e9814200a0222104ac0221021052087001365e00320ba280050323011905030a405e146040002a408820024a04d2688111060120150a08c14a805c12814b5600100804280221701210408005c8c999100189a104812418042022371051205d878201110a0100ac002088c14001086914200c90c000482aaaa0d000520060801aa48e0804180ac8316429050602408c8e02800006540180c62314480568022280e22204105003048d92084818c80a022a590149800030810b80a2418aba85000010440130042da08784282101d9a3880001a0430123400118139e020c2000520110a000c66021214a9084355c013002cc400880044200e0902059608078a42a24830002a4e80100518009242184100840da105c0501601340e00c00d75140892122102423010180130c60188216081e01c498002438a00098060059008084a880a0c802408aa8d4c12643a88310c20220088845301014002920043788089084045a00200a0da8400c4250b600443600480682000921789b912140131d120081012803804809848584a8050902a21202dc01a0228800022930d0115e32900094100a200540810a04488021010670042130200c508766900824900184201c505200e222a95420a828e0cab000403821126a242350000088810060072888567900e24980000033108af048d0a01094100110227084430200410220660c075892300c020112a5120840a000492440098d12614606801893805284220001c0806241c840d00165244402011580324400312459b94008201c6065820880a41810042f0160111858000b020e20080197040d24941e10108021248720c401300214a201b00487220a00204048595812211018400337940154208400060a4042941ad0044800c1a8dc60040687081380000010860166323323501911020348600a09c4854050600106608712a0020110c00a01422682003c484d020854a3024200043898204980059141224410011001e088c1000e050685e11011000802e00430401a84a574518242e070312104800911cc00006840c6028c089820242880546111241011852c18349a480409860a140504002c42004846c032033a043150380290c12460000488540804c0c1001c2c4454c4239a2002060860c40081851040390678100800711154010a6400c038001d343cc054040812004120f2c808e90303020108809021540818563540004285a0e00020093048e342fe00000101b2402410c0128508c086c4900403025111158080305002a04610921b1d24073801036030808400a04030824029141140262083f604410844428408223a32842fa1083400800202003190168a200c10cb80409c0108b0000c2e1004842018608a154615d00440420499200d60200d00208531791019000e0409202108043578130090481b30200780a0105a85834a00140420c03b422400140051484a50840704240288f1108050d2061402214282011430800602262306c9124a30801c10088a2c0009108c61530125201043430254c48c2850180508c012004c060e00823a80808221930a024380804490ca20010071540620068e32048848344401a90a022c0384200910240d0000870100e31024514002092108fb428a911a01010021888100803a54914c92145c10186211002a10509710124a0084920220018580810822804d214b10035401368b84440a211024320244404010747c00034102060a26380045209210c2024c9058051220301115c8d0461008026095d61f090204410801108c41800001c021092c0420004290881201e9f0a20891081184208d106040409f14121500c0008c204106b02020362308c8803503304d2080ad80829045210190008050a744084c25e22524c470288801000054024890038c58610810821a844008480508ee0c0012a021c20a01504404040139692450222096090c0490004c04002c65071804044d58012425b8064080902c1121224c8400802820021f9c40a4050a40060821281002c0402141480d2221d91c20923a260102020342c00c012c450030ea06890824e00880a104b241010a020c30152488200801904b001848902880acd4a021904e8300c0428800001da08c20a5d4044460818013110840062084ac1201290820c08a1a3b1c8000524121000b2001220408052384f8aa04154208089101408163bc0048a404080c4b009e00100000000000000000000000000000000),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x1036c358012d0082860c8d40258d2008b218006880402623080010041881203812980000b1586c41994672001201811aae63462800b7cb1c31044051c12110a0a6001a4118022a920c20194c2c0829a371129c02568408480054a2002024808404020c140e21283483cd1090c1d02a04a0c04c300801120020c0088023b050881244a0321622000900d8082062d4a78c729205a0f0002850800a20210821001053218204c4962998a1c1040106a8a0c43a040a614809d6204cc08e000a202028b07ba40b28407ea90450144196b02152218360101509b241012150e210001020844006022008805288162085483202d12c2852860e3a4a99cb0081b860589864608a204814110023404910420440000d00d102001c150c32500800288e115c2040500002060402d14062100004345900509260081080005020e592f0e10c62832605da0002842031400079e2120a5888a1018983200199f08c088400092008081046002005861390588c90c48408500102c040001144b2008101952008028010050301101c08690480b8a1201583b814650101552081559300a000a0000320800421409412a6c3c20002b13ad810d811a40e080426004331ca21010400cb0924e00011fec850880b043e148a0000202102146e0082460308a001214034d40401040640aa005c100620081008000800ea1148a00010840544c084106500310000068034468c42002160418014ad08502234ca008a1122538631a1056501074822e5304180bc88c8aac1200434085c00b334d02404948026856444020b5843801a66012534ca58e0140402c6642084c040010023002616020024088a26120542d42060a1910aa3c0c2f1c1d8a08000228620204c9b4ae3e305800444041c30c04293152200240082e00090300001c30020e44d688910199aaa0660440486009070033521d00884001300000380a0050411a201d8108237000152e3e0110f8006d423a0650c9c07011c043038077001520a15902228a015140ea842120051fa80ac8609322a064c8d2802024800021779a845361200200320404088115a8411141400039c02ae203221b503899004342204256086e452585000b0186040653141a1a5408a920ae21000d08000402200200681e080c40042802b040000040691121c104401b40d482202251919505a501409860a0bc4057c07c46b14704161202400040f20468012d008841822920216000030008222a9d40444401810d80e6a052a06a9916c00801009185b20108d80208520084001402730058600a0948c080810208001008145221825810e030181d930cc3148250b02710c41c134b1a43880052504720000fc0c8212802424c14328581c26f00026ad20611a6388018400316134b63448a08151288201c916c3042328261c2220b24c58015c4022d021001493056c8c88493d0818a144101ad4a9d0015f8210150a0c8600900660e2200641cb1684a40a9320c0934022401002107800528004224a46010184cd2301140a006500a200800010942028182000081440d1032208044b421241002220a006406118102c65622000600802004804ca051812100a2a00e080004710000c40030508010090a00102013b61140089000491a010c103a880404a10080808a8274583100400980c028400a020800c40458c8488509d04191141920108120bfe013200aa8025438c10481c43600829aaba012100014340082401d80c104c09800a020740818c7a1282d1601000f1c474101c020820122b8006490822000109828002a884010000806a843ca08882002648002304408c9064281112c94578c50490b31100990503920a767600591082263204425080884b0582421a8008a2001400108102990008300208e408006a00061310528015250800c0000082e40b3d9267b310847000180000938860230241014010614068c2480040008a8600205080224b4866008a20420ac200a41a600000810040e02143429328408274001200a32006008002022842ea5b0e40041086855a5d0a0002019a040002d0722431441040c0000421920082c405816018854015449a7b2540a4828e06500291207a0920001100012810400230510114090200080010a4870803301143f210240101414550f041053549c60891d1103005e040c4000000422011241481002004c3b0210341005a002000445828280223012a0401009012432801162c00044023280601820028910a208060640420c2530027005c7000c0881c41f070e44b0112ca929a826142586a400c81092d30009e80e911a0488625188068c613288040a309094944230492811834a571109184100010848540b110043020180184165041ea408022269050600000400c04048064273250030110a2910b0090c667558003884c60828004402f260308000200604204c882880560ca8be143880c8511d04080c81da2012219523a95a17c0020018a80503200a1881021508ec07078448d18c9a10000c6002005048a149801001408071d082400840e408282601300440200801d43804d44e46f04c886000073623015020e048a6000d34882b0680aa08c262d90a41108087d55c408e9200c812020c125a03940408821608600080c1230028ac080141010a0103c2000048040084e0028908ec23831417c00c93400cc90062f4029120920266e040804a00c0003284c308010000c41910020006108400920c511840001d106240820110900516549800a40010080a8860342a690ce4c840800789029265a02022000090358102808800620f48000648010b489509c435714c2002a4625013420a20048002c0802d00082804042711253b0f8d88b03450a51109640000082a0f0024a000908b04180c81164101000060068c2140e85048201080a4065000200500520044882c0110621008808000e0208e0e2cc084000936c1a20805136294d3c00b2188500012a8058124410484010820204800000000000000000000000000000000),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0xa64590240c040451214488581a0402b050118d0c247048a104a214080402268448c111220360001925c04141941002498809200240d8146014090407420e301908602c118b00102d188ce0000102029060ca00423180c841a18801c500020820f0610474820402422a22c801a4790400480490947210240a8906003e528044a580204e0012680480a59026a39032003006221065025010c3040c9142000260811e407832141508020280a01501222a2029a045911481860424025c10003412042ad10a5090080adc2442000801062951054c22e093048200304400882100010409211109219430880ad30485524804210c09f4e04c1464d000500c6004002800e91012400d2a000155864b30000c2411265803044202c2a09021398840e08089eca0025240810f198152488141802803c008052964114950064253b50988068000000057143042c60188008881250012004275042205410211251883d84004c200b21e0040814000c4c82041a10b11090209105308ac04d0402e8a125006000208000140043ad4090ce00021442269a806091916404011244010c1100e90007c2083440004688c31048862382503104442c00c4c140121350210c14004000c08301581400722208cb4c2044032022060042238c38048604898c30870440942040a00cd904244360044819420002c808480401c80107d4e15000c1400462504146a21008181700c0114820030213921012270184a4822c3840000146913080080824e4cf1802100c940c401e8211400620189281042a0a1600c042b0021142131aa38620100430012081d18868b4221b0400204040d484004c904a01002601542f8500064410c92308046228046808f20141f500248200188a985a420404e304440000504010449dbc4c810402720006c1e8007402b0200994d208069c0040196050008521a888018121200498c50803a000168810100403c486882482cc02842010062c304ea501009547004880004056c200504708c008080ad0800022410ad001604349081088680712268114868c01844032b4032090020125040103138b20202200115109900410c42a22d88002081283a0612000600021a602e1c0a011c4414800980a0808b08440c0101859259180005803840806d0040e0328060984914238207180a804040081f3060280285d40920300b4606a008e2200940c21701001100200ca36511200904408340c28c8406019428009c04140851844541003421c4050a8098882401084402020034283289680244580844028205430010a0b20060c71020228024d4aa00409101082520a02c0381215a9409580024980700a43920c0000219020d10780001202023780c083100a09c16504004032c2401650820378000204758a1cd28200006150e220100802c00885410080a420dd44c15884e6202080020a181ab28bc25c180090004810cd100400290025082e5c200940082424e9001a1382224356840004701208244040d8ba8022491869021011421502402082a08286e84211b120825a40800908284410018c16ba250808900400a161044a034862000d5180304048134c8e500c0509152004004900a2819021182c5a22216a00e03114080010842da10840008144603802b42222d1a0c4204c0a28049001002544850180538996409010600c55800230960291043428010048808522eb418c004110a084800812d208246c4210bb0a082a082012054214404204b0c492200ae8d810112082407100010b5612220e42c004b9212080148021d3a0852004a0010045984090004800c1d21e8a6ac0c282000820233908d41915d8212808041508801a0080402238543000020a59c28d71020000f602085340121a60100105341c82804608180f62020240000f0458204c200001824e1280700c92000d4814ad4240e01a02825208404481002a959200a2020471830026828400615020a011080d11200b48a60a1600202011084012088c80a85011c21600415110c50814101c800a14c0301098a18160811048024453629802004400407421814802238802b0316806024815d0a00a03067c08010100a80c7020e214490c8300a60381005b00810e00d0000c4d24d0c04018110868808280c80094111c40281c3a032c2000300024302e0a40820008da22a11841004c845440022020268e460401052402004826016a60110c018b09440b224700b0884084961034005a84122000085a80808018871050021b501000089007154804052b9061a30040210a019a09208b091e010040408b40002e008518c90024240c0088ac2508005034c01001cb0082594c80206a017000bc1b00027201040991edc9104010500001110639010212d0ca88c0020920057c14027880b100a23100862498411300050fa154032004029049900109581010200106c22168b08c5c082400610040230e2ac6421442006a1018034282a1040a48c0230014420bc0118149804200c7993920808008644b14000010e1a209290c072240424e420600209440180740c080422b141052310014180054395f04009c010090809a000214c0910036112104d98028102148110708618c89030900e18e22100302202601102196988222700140d406081800100141842056424014191801a1110460520e23089046188b10001160821f0004b80441840112440101344c48300acb2211420003984815ae1001400008200030052428ba0105901a886504482048446842c102099180014081003c26802190010de08c5244204150221057210024005240888008c031a106147500000000b008c856e52130054944134a500801e00a00c140892540cc7840812520029bc880838108ce420482a1a02110600d3244121800066930d540002a580124044b800a001003180500059314190397c81842100925509065a8088614c24844424810400042088011060020906483a21950454a3040080021121da80804852845aa10241600041d20121030c09444d102ca022a2240540280a020085414260f013c4083200021449810618405205304223006002604e2b204d280900b2400390200d29100a53e003048a81204271484900900104f12c009a22a21201020971043078208200051c008c2c10980c62100298304a020400003988c5a040068c41a03084c0638217010481403140d8120024808c9200414c14101d24c0003602244418910b2201008142290428907121858c40506a0102c0d089142451010181204d13280000000000000000000000000000000000),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x1813448110e82682000c0a10040217d0d00a38368800a6154000d008150001000116b000400c810008640a0596804122c0002d790110acc0830237a70a81c03202800140012059804ab08411423104cc012510082140682196080cb901010a084990b4820032100703107a0008000812594010a188c4a04091e6d2801990040819095a504212202022008800104c80600e1415a15038100a0a834c084820200a12c010123315046288a02ba200004f1a83640a4500200a08842011810900b902440040458400088028730212e2a403040c97398088203002002014109045701e8b4010a005000815e41d02700908305040c002400008208800402209445604659f981a200088010045c0029a189dc09508880214a4809020009402508580a4c48432080834409820221c1006242a9c08c10920920000a4300428340e0021290261000524280285042c0480410d70055820080a03409410da712840116201601983000405d22a449000340081800408f0821a104b80112a04280008d000238063c9280013501920602e1000012800b0109048051067097000061c40408493221491188040b6c005582c020100a25428ab20090012202014b1811326615100900860440808690404c14040e028500c58080321031400421120210040039514102846800e2aa45a288404c030920201901b8689c0408848c508a221701fac08193420001048a04252000c8421e0009408cbc0262101022661802468041529405010a040200c81184134812c080880c9002520248400e42010865430100b8900073902711204610140e093304aa1040100102d041416300041d21190a0148c241046806060208984660b08334018082884871028024221501005b50200c2108b2a3254800c9829200947810153493600040e10000439220408308304480411010554286012474060c840702022683044200c04901488058c1000c090cb8410c08422c50a04388266403000094140000143620091104dc6cd60004a2c02a0a12102200115298044100e2114c1c00580911f000d381250000411a132214200c404031272049008404571448c008924c43805c0080220d1038084004806649090bb41c12a4022de881219420c24a0a040082151000cb42128474004400022058002c0050467010a8120682092490804152c18342203a2208e9083e4520a4102041104c0000081248120390410807611c0828215da12106000510292230151c81332613004a06212005000c044113a102822060480b80412046024440a20a04a04420c8300c20c425500543a82064068808c25140110a22828a02b38211242028344401a18088ca248010508880c600200c40403804021e0b081085ec16010c803602910040120851d004c8060c001c448100cb4040301281e20450c0c2204021d2001284142226002604844023020c030c40050c4184c10b00122a061830014a048942262210204001176a3ac00800000058ba41009400a4800c31e91300010005701b84020041044a2d250445020000682c168e082042984018539882c00111c732082908893980c0601842802d0828410d9000019562062a600908081c108c01642a50d210858c048040a0500278285e0084836028042080cc03403218480280019f021020020942d1823100188134e0210841621004d8600000ca0308c469320240021100210052102049898350682925c15a8000080580014a0e1978008af0040048003980107480a8900430402843324a008124140804512001160d80485028085202040764820480804080128864018229300211a46111820101a02c0d10f004020b71c80000a002414250408a174c1404a01b0e080800750060190862821033241330073850e1104000a18000c291410508260816455d808351204040428280fe2400380243141439100400086c158081270280c200c184034002b4908a10ac90e211804232880010248430047a840082209909b3074888881a800100ca0241890060105328e1404004001611c004220091889183100442207c0030083900149000b20384521203240288003780082c380216a30408aa50d041c10302050b44910020c0006063200c0a5042e02100851918c841020003228010402094400d3998808816734c089000240510400a320307022307184104401106040c4020208221590c2970d2018112000612a10e4020930ac1d5d00104128b2180080020009020412d800111c92000000441241fc85008408000048a888ac00a2250a4964064100901a8080544102380c500400489560408982f40b886641a0582888024301200700024111510a0108000036805050020d30208c8592901e0212005a810b00021a12210010850906400060088602f19b28021533481023800130003068282a09a40400949961525100840830052c803046300c80000dc02196204409280884604148020002e2018018863405a1604003d064cc01040500821801d20c0600808a6148d002500a000814a8408009a10c81844a08512062910c000910c280200c203844442e8a10014064730040820f4016480658405824d866008001590908023208006a6130100f400041ee80020304918000090f41104004848a010a0aaa4a60a42040a220200d0104048501048000c842b0220a1d810854209150012d5130026002801902080442b02278002124252030ca804e1e28210828200400228c08aa1402a62060420852543710404840040020320e4750900029481206b0482800604280002188d1a98201800283a10c843c44a1004604a10433444a820811600038420a8c00021903044a0305148064581d419b009650042a0000108203aba5403300330014140410809a888144980c4880a42006229800300292006109914804880d3711b01058245910293285488805880043410a900220000f0a4c00820a1a010902542312856158511848105080c001800090d25080204631c50220d0008911f08a8806202400d409c701b0fb0618006000882068080a04dd021014110090400aa04c08a000a2041729514c004042a440120092801054c14822c8071a5824680501838070324d0100600081412440608018b4042310900900421664c3000078792008c024905178a01288480041120c0884c044c21504553604001408c001c3c4403a10020400910a10c1000c2022641061cbc01805020ee2298500400028908241600009a20a002f8d6802a006308800100029d4442400014288a20311100506400000426714085406202824c513001d124984400c520111480d08000628472ea245c010300043019c102850e00000104002c169a4d0101c0603c800c44f5488cf3e6f5b41f507d2509830ceed50c),
      (149,59,5,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x10000008098915443021040900807010538420b60a0015e1920881a000c3873003c1220c401c6501321002598b82869040bc002081d0884c6e10080092008083829022a0004b8000204814510098402501001e10a0040240a13828800080703900900022b2004924498020202804400841c04002e50e015000410148020236000200c262cc05d20821516800193201128c0c044443293280208402a204100023021234088410085098233e74aa0129008a6004040031942001952ee828b19560002048f40c074093046000204645003c40849e228a010d39dc20400a0c22018a788404a14478c9462201880a00040b992121583481c330a56880c09b040a38980110220450a60411cec324010490882a1141271009740424404441000d0101002840000a882010490f13c050120830350800a0900024440503a82500200f8480241c024507420000005a844aa89a745e00411940431260491120100001a402a800100384a6200400b02000600540988c00018120481425011d488200cef430501800a0e1c0900332280440426200240288700a7044908288000003241482c307511506140284f814a30802080c100104742810094c5b840a0000014004a009004250b05801e0a000200c092010808001d8400800a1c24c10a2809111d08400a002020420040488e00800442648254fc849c925104a200544a2122ccc001010058080a000010040664184a326049800040040221280a1054104042080600a840042100140030614c0090511004b000f1812002540c50a05240a0010088a00041141224815403a415481c68002809e0c56050162012228040d140300148200417001009160410520ae00824810382c0e11a01001ae52520838441c414840018860001112844004100001ac0e13006005284d1a40480300009041208152120400350893a011012003a0122041c001210050000001ea30ad168d088181188a84401c02049023a090010009011850200032000b88a8d222040b6806420000f0084c00d44442244e060b5860e0e02d00400c448359860b00618454e4402435040100230071872100a00b0404c1228a00100028002c915217c82900c2a0891881499519004e4047704000005158104064810c520d9ea487009041c00a1110200d090248080406c50004810c0200341040e0210c00408004ba820190142044007e0491682108100011893800020002111834ad99003b10197c44290c0000126080242049103400023123600c185001088cd2000000880132e010060280012911aa11c4f4107a320ac644a4013004220a16de40c0a8c422600128408444f9aa610aa40a01a18402c86008060e1388289291108810828218204040008014202841014001ec005058a010031100081a00a0225017a0aa6208e10c401a2090800a161240432915580280d68c084129002555088344134e008862041d810200c5c6d0148000d2c188b300068f0414249841130c023882125084205b8910b25c41320281006a1018301c41888ac678928480c9c20c418101240212a61214c40856c144391209400c1804000014c41a40420201010e4508a10a64202184f0002101e218850e05533a011888e210801200848520805800a0905840081408188482000006802402058123260102082b220210f2d998089800a8461010012e24101a2649141825449b058028108256092847114930500c40480003210868412110005010488e8489000008a2a4a420090034025200184800007c10801a84600040034421580103249c0c0111000001f300010b706406ca28cc405108550100a102801d1ac8a5800211848180c40ac24194302694820064646820a400e08220309be387000a167040c4209018019000100a821e02800088413410828b2849842400608193421217029a086c1c1b082ca074242164c083001210c90a68a0845641088000a03c20a8040004c00c048211810534280070e3ec860220838012820b1313002094b20614c121a81180c090c42000d289ac5c00a042804055084501198a29b0130768400067c400004440181c9260400d42116001000310ac00841f0000090c002520160048021292a28800004890b8890405000442410b0842600009011005064944710a483520840a00d06c91520c1449322c04123a400404310a800c880ccda78422226a082040326240d0201200b0000020908c081408010d0482800d008250908024008423880c402e655038508c23c042000790c20213284688513840402021012c11940000100c180148044e1141b50811942432a420124040c11821c98090a48f31a888c11c060c042b0040a026411d268448ed02108524208e201864410c92141078b0006688c1a580009405b1d1802040dc1023088039641160885552004a410818b580a00d544a61012434280084822c01184388232a82f4852202802c0800446004028d05001bc00140410a021400800101020c20a084088444a48a08c43830080309a010c2c02812a8432acf9110810a400322118a81813db42822100640129131a8262f041791c42ac44a4000a0300403a64008c0000025988840050c18036246200016044900120083240000184a111f4c046e004cda960c54200020000e48c4000408420b44903f0011021404c020ae9000810018420381041600201840900051b01008092048580204442801c104805092bcd82518409301040d4500000107710139004c54c9408c4882a1804a09f425449a000a08040028a24190106802804270c70062004010161201139510c3006830cd60911801005a0383830d6830391221111580190807800021300b781022258a88e800260002050c404800400482620490201c0110a88c40c08858b45a862bc004000500424001c1022402e002404402e48856001024254082410480006009012c590a50030064381ac00004100110a444000308c001094114110e0825253ac00402c4381a0e040920803ac2504103448040074100209400601458100a204023405035183c80a000b1c095412e0154093241441000288804002812502851815200240c7800690044504801943060014004210010a8030082101041504280a422010010000c90326290c13301004000028080d0040400199a242290500229045249c909f9520932110008038890180210202002801085c44480a2841921c28008010dc000808402481802000283c00d06852100480290014000002810ed1948040a171040040808200862940f90a0143054457061a0941260800008a0849107280708a01200232101100a22600481c382800c050617b98020895c405214290240c000188c8150030002068010023290e004000aa012c00004024449032461014c410035172c8aa910ad000000217051201c120090f84200520ae05011120004828008560608240501e47849040208a800010a004040580041110102101748047241442a088490401261b9c4103285102204400c8e28106c81808b528661c0960d42424ce810002808c02231498f114290108f28c022182801021dce584028a23c90811e0051310200031064817018178902000354c68a0bba54c00214c60010100328804a402a973e620cc5080410881624206200041022a0108200a6486111101818a440264c000b45420825d019a3318020003620200940410005403853a00101c10801100a020200c912490026a20004804e070080008a0e4281201002843c004052010c80451409020000e90002a204a0e08080248008043a190885c082001e8104b0a0e8cd20042640531c01182241e00670e18002c08824c3d4002836c210e50407008048104206115448c8080000053d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-4161) 1040 3096 74304 256 classes (41,44) 1560 1551 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4289Form8

namespace FusedCofactor4289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5516544641) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4289^2) : False := by
  apply PowerfulCofactorCharts.exclude 4289 5516544641 66 [(-4161,1040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4289Form8.verified
end FusedCofactor4289

namespace FusedCofactor4297Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5509695512 (-3145) 2928 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 5509695512 3094 74256 (-3145) 2928 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3145) 2928 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3145) 2928 3094 74256 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4297Form24

namespace FusedCofactor4297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5509695512) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4297^2) : False := by
  apply PowerfulCofactorCharts.exclude 4297 5509695512 66 [(-3145,2928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4297Form24.verified
end FusedCofactor4297

namespace FusedCofactor4337Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5475766069 (-465) 4312 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 5475766069 3084 74016 (-465) 4312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-465) 4312 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,7,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-465) 4312 3084 74016 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4337Form44

namespace FusedCofactor4337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5475766069) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4337^2) : False := by
  apply PowerfulCofactorCharts.exclude 4337 5475766069 66 [(-465,4312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4337Form44.verified
end FusedCofactor4337

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table4097 : choices 512 32 [4097,4129,4153,4177,4201,4217,4241,4273,4289,4297,4337] #[0,5,3,13,0,3,5,0,3,11,0,3,7,0,3,0,5,3,0,7,3,5,0,3,0,0,3,19,29,3,0,5] := by unfold choices; decide +kernel
theorem exclude4097to4353 {b k x y : ℕ} (lo : 4097≤k) (hi : k<4353) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table4097 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor4097.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4097^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5687575724^3*4097^2).trans z)) limit
  · apply FusedCofactor4129.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4129^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5658151598^3*4129^2).trans z)) limit
  · apply FusedCofactor4153.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4153^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5636331746^3*4153^2).trans z)) limit
  · apply FusedCofactor4177.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4177^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5614721047^3*4177^2).trans z)) limit
  · apply FusedCofactor4201.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4201^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5593316312^3*4201^2).trans z)) limit
  · apply FusedCofactor4217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5579159368^3*4217^2).trans z)) limit
  · apply FusedCofactor4241.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4241^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5558090998^3*4241^2).trans z)) limit
  · apply FusedCofactor4273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5530306982^3*4273^2).trans z)) limit
  · apply FusedCofactor4289.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4289^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5516544642^3*4289^2).trans z)) limit
  · apply FusedCofactor4297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5509695513^3*4297^2).trans z)) limit
  · apply FusedCofactor4337.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4337^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5475766070^3*4337^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor4369Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5448995776 (-4081) 1560 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 5448995776 3076 73824 (-4081) 1560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4081) 1560 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,7,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4081) 1560 3076 73824 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4369Form12

namespace FusedCofactor4369Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5448995776 (-3569) 2520 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 5448995776 3076 73824 (-3569) 2520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3569) 2520 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,7,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x929d2000022668288408080425520620301a2132c10081a21823034011428c247808340808a210710442020250360280b14a0081212825020058044a99c004409804ae01a0060c080204340d4281102000f1000520cc08415200360286001810086e2280020288243cb002c01080c944008831452c208000c087833130a6a0880a021022000b4017a2a084800801c30089dc0605518200914c880a04204c8880c1b144080c04204c504005038c8100c210842834282800ae003400c68618c5000c06882212312c125044080d1611428001c4354012c882c8024003328004c0c85458040008283241080090a06000f140000a41a000e14c00416802611200800383d4269885010120530440111c0031601059488080820482500800458002d449091144020000d8820015a5844612060043020c82c8031040a6410049001a80859014080800844008d3602990149902069228300901580108424603115420d4802820855090423c04c00a08c53a01000022602500426d002c5881ae4000002800452003c8286058844830e0022042040826221806044888020b000a5900008a4b1d0c4104082044161e200205d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x1d202084d8302024009c0000020110056410a8482428111c750408413082081095492122434100000042052400104001000000264008020002014004441514688c0405014210910000000800944009800006000025240c490e100284a01c038254d8010a2b40090a0c0b40050303430305505034448034451c2400004400001880181800100000860100000555a2a8108680b2870801c21c046012010000100080831a440001bc68100880000100482000101081021800160498302814181808042000400201115454810441c8222402000000010034000029002404200001800201001804100c00402000c000021012004a000016004000000020122209c11040951544402001000210080c0c140a060c9034000c204084040002090040000088040b1ec000112c608080040000402403101c21c00870a680b0840aa2d55000004030800004000c0c008c0000110000121c511600911605055060616060500168182848016a28400d9520e01c0290a00438491812520000300000c801148008000000448421405010188b1454111001402000200801320000004001040012502100000041612242495484082086410810571c440a12090a84135004402000001c801202060d9082025c000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x20b104310216011053091120e9ca200401844955160c0a0480800100e0012d9440a1436083140390c121689044098c0000448fe106000804724120d005d408614018c8481055182120c020608c010234404201ab0b61050d42102060409180e4928010c1c051142008c1c84e895000048120051e608420a020500a320c9120200428c844065344a03326200002084c88546640828508400510b9010421181104023810006dd21585f090c002001608050221a020a804c40880c00247824040899450914580210038020000940b24015518484060008a56011908a3200d62e28a10002043993111042016402105e42109120025268009390502041e1250d033108c049400808df2908624020850c1494000441019405090a61b88021e04621a00024200c38120d08184824098007082c0086c08c010267c240c401008e052000e1aa0220001193506008500013a060a808ac21183a11280908080d14518414e26b05680250104883005960001c1b21508940b100900714c0362c04011102c96d80148e001080214060278340042698810a23805091112810824184c85cb1003005211848291b51002211e00c080641a32065402482002582b02555480408d02045438008886021010010406d1b4107232802a0004070960068071e8110204190a0548600ab82080560221a28820052c0210000b604201f10193110c9012850b08028052408b0420d4024101090c83e180005401628024290f016030010b640840402d72048200c854500000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3569) 2520 3076 73824 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4369Form20

namespace FusedCofactor4369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5448995776) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4369^2) : False := by
  apply PowerfulCofactorCharts.exclude 4369 5448995776 67 [(-4081,1560),(-3569,2520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor4369Form12.verified
  · exact FusedCofactor4369Form20.verified
end FusedCofactor4369

namespace FusedCofactor4409Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5415988936 (-1209) 4240 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 5415988936 3068 73632 (-1209) 4240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1209) 4240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,7,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,7,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1209) 4240 3068 73632 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4409Form40

namespace FusedCofactor4409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5415988936) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4409^2) : False := by
  apply PowerfulCofactorCharts.exclude 4409 5415988936 67 [(-1209,4240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4409Form40.verified
end FusedCofactor4409

namespace FusedCofactor4441Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5389940681 (-2759) 3480 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 5389940681 3060 73440 (-2759) 3480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2759) 3480 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x1221e21390910062380425900806480d24085408c028400a0420ccf800e291c310183000040006808c029b04085b00800d156008c806154005805c06028019026189021910a44280004818c00a8a802019c2900f248400016400810500425ac40c80142000150da024ec08a0100621036a2a10440028320314243a011002414208058255a58262500400a0008621998005499048d04007104530400a81801a391a621900b24000810000024210ee0a21214008e9420c423d80160902086200445342012048d820e09828a021225454304008c594010a0388010c021222200414001816600c042427008911a20c0200107300050911050824024400010640970d2a88121136480c2200081405888498820890024ba008200101058842030c8243c81480048100a44a085020b510082400408206546050a20414062220884058c10240404a23653284001080a48481608043072cf088000290800c6c11c01510400940152904e05420090480818600c81000ee8282900c420020141f0030228012c194022610d0183048400a15041000854060f2080d851800502020207520c061a82008041206a001621085d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0xe26bc94871e50b18252504600e511a4f6a18c448abf244aced11860b7d14bc1946af2b30134bb2018c0d500c86120444242312b0b1b4280824007b520c60eed9ec2a8501709050439b28260914c82d000b30e902632ef442dc341c3418037e48dd869b6d1b059502cd3f0d65049723555287eb3c240c703dc7160054035c2da3a00689908c821a32040405a6f28717a9cc547893a0f58aca6388a40508760468a990182e449b5cf90038c8026e16382d87418c220000b9b29f9c048c1b82d09dd0104e808a0c2c4a5946c825c7762c110283681072862c54d020038312880233522453814140e51225662008a460e00205951a30a7040b60a0441a2771d209b14d291a982880b90405dc81a0ec18901cfca6ee80002218c170da0e343b20098e00479d6c913a0c04cacb103708501288e129a8d782e48f1519caf470a7b2d01090262c209884c8b002e2da1d6015001471de0718121e6bf0a55562749053587e59a054d06c5b6cb0dd893f600c161c161da117ba63304b8668005a099448320a6ce10504834050aa1bcdbb8338256f0012080a16c686a462121110243098055818c026a964066a7ab14c1e945f6830c45b9a9127ea89118c2b79ac453803105252086853c70949eb23b713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2759) 3480 3060 73440 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4441Form29

namespace FusedCofactor4441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5389940681) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4441^2) : False := by
  apply PowerfulCofactorCharts.exclude 4441 5389940681 67 [(-2759,3480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4441Form29.verified
end FusedCofactor4441

namespace FusedCofactor4457Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5377033534 (-3735) 2432 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 5377033534 3056 73344 (-3735) 2432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3735) 2432 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1212a94a8808003c7124211982010118a810510830a6958094080900b6b31060380700392a46049801d0894042d80104c43140c34c015780010c12003620a8aa12181410506254201152002013d44125014041382412383c434800948804324c1228000668500e8590348046e88201292f126020a2102eb410150788400400c8410960a1136040568301851493644388a0213006086713200b0007c00a831612f0242a920300c940a208c64bd00004030411100030091ee5448d2a419204200b85061095cc10c412105901364800eb0000c11c08b8f164005420c714060508a80002640cb02b08190a88e000006930c280204118a200052051cc4801242ad41a8182148406249181d20733541220860020012e610004c200d18627021100902242400b8602812902444a048714888d140802c2b6180000d711380201410202480088da0e09c128102202d16470824395008521882000724908072a88e22700864d002088d60a850012b60c90141503122002c8a3984002591701a01a0862800419a09802c4485260082800740e264210060104901f0a014414223070488ec110444c100c1c02508891015096000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x143020541030a834005000402c0820040100250c28a800018b210002c34a02a900004a81202820299400008800018910830010500602200d484200000a9000208508a288e0000002180d0200a00021090c01880412030902025301022c830200608440403064100240d2a2880000c22828000b8220808a20a06400b250040000440a602888800008584a0001c0680102848408210214140020044013162010160c08802644010006102218024220000684820884080801a0705030240028788002401600004000a18a21420880a01900282044800c188040001500c0a002489040100222200401048920028180540001008c180091020a004c028088214228c280010000340120008f0a001206050702c0080810882090b0000221200c2204300040113200881834040234640110020014142042081090a0400b01c000290d080000888a03281100001005268013028228808220e8000a0a21800008a2a58120041306010110830020609a20406520204860241008c018484200028020580c2000000388a28850820004a80000210958022030050400608448c00008800014ca020a0240a900004aa02961a0004268c0000a8a185200401002081a01000500160a860415020614000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3735) 2432 3056 73344 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4457Form19

namespace FusedCofactor4457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5377033534) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4457^2) : False := by
  apply PowerfulCofactorCharts.exclude 4457 5377033534 67 [(-3735,2432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4457Form19.verified
end FusedCofactor4457

namespace FusedCofactor4481Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5357816949 (-3969) 2080 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 5357816949 3050 73200 (-3969) 2080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3969) 2080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,7,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x801300ea428223104321000c11482a28012610702b4049c20402004af8028a11e8300a10101c0045008912a0c46a1000c24d0420382046900007120c02e282c100258d18081020402a294116408002c8210702832d6488000241119021008256821400844a200589ae30060c80140a520322b31004003a100114a82910a0421e420821001e050a619034808000c521888909604500d04483380070c08849000a417a60105520481080502002d312c084038120208900cdc209a2042b024807044043400061386c306490007105035002214054c7840902418032860022a600001908c20658040023b100a80a230d0181003048530095201024220c414004c0835a220848cd12082c22040810d389001104208422d990040089088c0007011c10015a1202158202a64854402016880a2021080210705c703a0040054021a09a108002104868020122c6581290848e0b46084204011898202095801e0c04511c80480824552108c4046800248c830400b08800ba88c215041802c1009e00a03020526988002e4062e02044400810168801826160128113850004014068327c08094188020ca40402800d20449800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x1180c8285a2c7254158fc90b071c66119117240a275431163b05600b0b1245130b015f014261c4079417323692d66633673c8194548398862c17f0005f53538510143505d016b4b34e8d5a0126360b2f966480e1038fc00d22951215b5bd0043512040a8baf0222a60188a51030ab5b220d9020407c1b0ce414700688d9a7f00cd1c16289607bb15172068cd38c2dc20421db006204492b2c8de15a58d50984a420e1a6c64184a2561b83ca9c1520c399681202396dfe1051524f230b584100630a28b1d33f91710f04110fb840505ca06ca916c98d4a02322ad7c455d81178e86994446ab6ab1114cb0b8f440dd511f5aa26202958c9b44a9b029d05010ef84410784744fe65c68a286300410d6862792545043fdb4e20240b4ce182541ca9e0ec352290c131b2c3821290c8558d2d43d89a6a491023006dc21021da18e598b0274546ef0348a341c59807f2cd88b0071413986c1f010204d8226d6a86045288c032a2207ae8a81024561005ed6d42454a25801f8e043809334fa683632402d58b96696b405d056140450e5657d0007f41a308ce09514c09e73663335a4b6267414f011c321407d4068645124686803506e3446157228127444c4331c706849f8d415271a2d0a0980c4000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3969) 2080 3050 73200 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4481Form16

namespace FusedCofactor4481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5357816949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4481^2) : False := by
  apply PowerfulCofactorCharts.exclude 4481 5357816949 67 [(-3969,2080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4481Form16.verified
end FusedCofactor4481

namespace FusedCofactor4513Form47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5332460070 (-95) 4512 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 5332460070 3044 73056 (-95) 4512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-95) 4512 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,7,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x82009021806b43150440540904778100a1208e410900062030e60a100126180218048040a940107183245258020414328610145942090327026a21080540018072c061013437074310a09400ac5809b3308680056c02c00018b1a404345c22409929402332865908c0489112000ac40244008914048003222420441828a235850d02015c9e8220100028130500100310c005381282040c80455000150885810282803b225114840669541a0305688e0269840e04342000831213200013401008210126020909444a0404081a4600c8410001c2421216c78007c24c010a21b04c92d2c081856116a16d60002081847a3462d0245437020351a24191000028c50068a0022b086c320001c6c28a09104a2474221a98b1c4008c03169022b007a3404d72880b4440e02993a0004a10002c2228121701ce8098e08403b0d39012606610a381ae23100300a4088280200a22434014523582302083904f6604500001181c180420005825041902104acf0199c0c01402048d00a0a26a8194685031420618064020b80802228808539cd12ba2a1210219103720a4801e6916432032c8a0040a40828100003e90e29d800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-95) 4512 3044 73056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4513Form47

namespace FusedCofactor4513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5332460070) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4513^2) : False := by
  apply PowerfulCofactorCharts.exclude 4513 5332460070 68 [(-95,4512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4513Form47.verified
end FusedCofactor4513

namespace FusedCofactor4561Form31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5294981571 (-2639) 3720 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 5294981571 3032 72768 (-2639) 3720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2639) 3720 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,7,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,6,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1664400004b949012a9080404084500834c84580c046a200b03106116050102c101e24314101010882382114100528d01406c0a80680102905212120190220039952010040c1801601d0004088142b02c2a0840cc1280023c8180061406c00484501000511d8403010803400d3c2410d28a3044008a50c8cc1e103000101102101404415901210545e802d00180ee44030e0041011328900418aa2360c0444c8108120a320420301022210c0204c702800750014142c1421028c61858c00b00348c48441160300a21a2c04088292134802ac2380014005330009004d04000201a2a130320142400420930505825000028f0006005a0800ca1c0012bc1c00100488643281202028465908068c003888022104810404044a6822b4001a200100a6c0001008a22424486221a5a80041004d04c1030801800920082650208c04040a02684056099406cb10022100305125810264a00624210801a8090105004ac10aa23003203c42090aa110000201728c4143400b64200a4064050000009d60469a061413c004a2010811001c304884220601844641020026940034100444208230b8d25100010011e1a08810422b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2639) 3720 3032 72768 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor4561Form31

namespace FusedCofactor4561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5294981571) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4561^2) : False := by
  apply PowerfulCofactorCharts.exclude 4561 5294981571 68 [(-2639,3720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor4561Form31.verified
end FusedCofactor4561

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table4353 : choices 544 32 [4369,4409,4441,4457,4481,4513,4561] #[3,7,0,3,5,23,3,0,7,3,11,0,3,0,5,3,0,67,3,5,0,3,7,13,3,29,0,3,23,5,3,43] := by unfold choices; decide +kernel
theorem exclude4353to4609 {b k x y : ℕ} (lo : 4353≤k) (hi : k<4609) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table4353 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor4369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5448995777^3*4369^2).trans z)) limit
  · apply FusedCofactor4409.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4409^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5415988937^3*4409^2).trans z)) limit
  · apply FusedCofactor4441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5389940682^3*4441^2).trans z)) limit
  · apply FusedCofactor4457.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4457^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5377033535^3*4457^2).trans z)) limit
  · apply FusedCofactor4481.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4481^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5357816950^3*4481^2).trans z)) limit
  · apply FusedCofactor4513.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4513^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5332460071^3*4513^2).trans z)) limit
  · apply FusedCofactor4561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (4561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5294981572^3*4561^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt3841:k<4097
  · exact exclude3841to4097 (by omega) (by omega) pr co eq lim
  by_cases lt4097:k<4353
  · exact exclude4097to4353 (by omega) (by omega) pr co eq lim
  exact exclude4353to4609 (by omega) (by omega) pr co eq lim
