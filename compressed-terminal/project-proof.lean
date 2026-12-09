import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
import Mathlib

/-! Certify a congruence class of quotient sums using prime subset sums and a sparse bitset recurrence. Credit: @Oceanswave. -/
namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
def W (p : ℕ) := p^4/240
end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

end PrimeFourthCover






namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal

namespace PrimeFourthUniversal.Compact
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
def sums : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182, 2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161, 3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009, 6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683, 11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089, 17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410, 25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891]
def base (t : ℕ) := sums[t]?.getD 0
def width (k b i j : ℕ) := if j≤k ∧ i+k-j≤132 then b-(base j+(base (i+k-j)-base i)) else 0
def build (k b : ℕ) : List Shape := inputs.zipIdx.map fun (d,i) =>
  (List.range (min (i+1) 75+1)).map fun j =>
    (width k b (i+1) j, if j=0 then 0 else d-(inputs[j-1]?.getD 0))
def guard (k b : ℕ) := b-base k

theorem single {r b k h : ℕ} (at0 : base 0=0)
    (al : compatible 75 base 1 inputs (build k b)=true)
    (v : validChain [(guard k b,0)] (build k b)=true)
    (selection : solo r k h (b+h) 75 base=true) (opt : (k,h)∈options r)
    (fits : k<(terminal [(guard k b,0)] (build k b)).length ∧ b+h≤base k+h+(slot (terminal [(guard k b,0)] (build k b)) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r=b+h-ones (b-base k) (answerWord (build k b) k (b-base k)) :=
  bounded_count base at0 _ _ al v selection opt fits rlo small lim above
end PrimeFourthUniversal.Compact

namespace PrimeFourthUniversal.Cross
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide PrimeFourthWindows FullCountInput
open scoped Classical
def readWord (k b : ℕ) := field (fastRow (Compact.build k b)) k <<< Compact.base k
def certified (k b : ℕ) : Prop :=
  compatible 75 Compact.base 1 inputs (Compact.build k b)=true ∧
  validChain [(Compact.guard k b,0)] (Compact.build k b)=true ∧ k≤75 ∧
  k<(terminal [(Compact.guard k b,0)] (Compact.build k b)).length ∧
  b≤Compact.base k+(slot (terminal [(Compact.guard k b,0)] (Compact.build k b)) k).1
instance (k b : ℕ) : Decidable (certified k b) := by unfold certified;infer_instance

private theorem read_general (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (ss : List Shape) (K guard k b q : ℕ)
    (a : compatible K base 1 ds ss=true) (v : validChain [(guard,0)] ss=true) (size : k≤K)
    (len : k<(terminal [(guard,0)] ss).length) (width : b≤base k+(slot (terminal [(guard,0)] ss) k).1) (low : q<b) :
    (field (fastRow ss) k <<< base k).testBit q=(whole ds.reverse k).testBit q := by
  have e := shifted_bit K base at0 ds ss a guard v (k:=k) (q:=q) (b:=b) (h:=0) size len (by simpa using width) low
  simp only [Nat.shiftLeft_zero,Nat.add_zero,fastRow_eq] at e ⊢
  exact e.symm

theorem read_bit {k b : ℕ} (cert : certified k b) (q : ℕ) (low : q<b) :
    (readWord k b).testBit q=(whole weights k).testBit q := by
  obtain ⟨a,v,size,len,width⟩ := cert
  rw [same]
  exact read_general Compact.base (by decide) inputs (Compact.build k b) 75 (Compact.guard k b) k b q a v size len width low

def both (j k b : ℕ) := capWord (readWord j b ||| readWord k b) b

theorem counted {j k r b : ℕ} (lo : certified j b) (hi : certified k b)
    (o : options r=[(j,0),(k,0)]) (rpos : 0<r) (small : r<240)
    (cap : 240*(b-1)+r≤340250525752) (width : b≤1417710524)
    (tail : ∀ q,b≤q → 240*q+r≤340250525752 → Reach k q) :
    missed r=b-ones b (both j k b) := by
  have bits (q : ℕ) (qb : q<b) : OMA.S_oeis_a121571.Rep (240*q+r) ↔ (both j k b).testBit q=true := by
    rw [option_whole small (by omega),o,both,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qb,Bool.and_true,Nat.testBit_or,read_bit lo q qb,read_bit hi q qb,Bool.or_eq_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨i,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,hit⟩
      · exact Or.inl (by simpa using hit)
      · exact Or.inr (by simpa using hit)
    · rintro (l|h)
      · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using l⟩
      · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  have sz : both j k b<2^b := by
    rw [both,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (both j k b)
    (by simpa using sz) (by omega) (fun q qb => by simpa using bits q qb)
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,limit,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach (k:=k) (h:=0) small limit (by simp [o]) (by omega) (by simpa using tail q high limit))
    · rintro ⟨low,no⟩;exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq];simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Cross

namespace PrimeFourthWindows.SplitCount
open Finset PrimeFourthWide

def bits (x : ℕ) := x.bitIndices.toFinset
theorem mem_bits {x i : ℕ} : i∈bits x ↔ x.testBit i=true := by simp [bits,Nat.mem_bitIndices]
theorem card_bits (x : ℕ) : (bits x).card=x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem pop_separate (x y : ℕ) (dis : ∀ i,x.testBit i=true → y.testBit i=false) :
    (x ||| y).bitIndices.length=x.bitIndices.length+y.bitIndices.length := by
  have e : bits (x ||| y)=bits x ∪ bits y := by
    ext i
    simp [mem_bits,Nat.testBit_or]
  have no : Disjoint (bits x) (bits y) := by
    rw [Finset.disjoint_left]
    intro i a b
    have e := dis i (mem_bits.mp a)
    exact Bool.noConfusion (e.symm.trans (mem_bits.mp b))
  rw [←card_bits,←card_bits,←card_bits,e,Finset.card_union_of_disjoint no]

theorem pop_shift (x s : ℕ) : (x <<< s).bitIndices.length=x.bitIndices.length := by
  rw [←card_bits,←card_bits]
  symm
  apply card_bij (fun i _ => s+i)
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact mem_bits.mp hi
  · intros;omega
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Bool.and_eq_true] at hi
    refine ⟨i-s,mem_bits.mpr hi.2,?_⟩
    have := of_decide_eq_true hi.1
    omega

def mask (w : ℕ) := (1 <<< w)-1
theorem mask_bit (w i : ℕ) : (mask w).testBit i=decide (i<w) := by
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def holesAbove (b s low : ℕ) := (mask (b-s) ^^^ (low >>> s)) &&& mask (b-s)

theorem split_bits (b s low high extra h : ℕ) (late : b≤h) :
    let A:=low &&& mask b
    let D:=holesAbove b s A &&& high
    ((((high <<< s) ||| (extra <<< h) ||| low) &&& mask b).bitIndices.length)=
      A.bitIndices.length+D.bitIndices.length := by
  let A:=low &&& mask b
  let D:=holesAbove b s A &&& high
  change _=A.bitIndices.length+D.bitIndices.length
  have needed (i : ℕ) (seen : s≤ i) : D.testBit (i-s)=
      (decide (i<b) && (!(A.testBit i) && high.testBit (i-s))) := by
    dsimp only [D,holesAbove]
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,mask_bit,Nat.testBit_shiftRight,Nat.add_sub_of_le seen]
    have less : (i-s<b-s) ↔ i<b := by omega
    by_cases inside : i<b <;> cases A.testBit i <;> cases high.testBit (i-s) <;> simp [inside,less]
  have eq : (((high <<< s) ||| (extra <<< h) ||| low) &&& mask b)=A ||| (D <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases cut : i<b <;> by_cases seen : s≤ i
    · rw [needed i seen]
      have early : ¬h≤ i := by omega
      simp only [A,Nat.testBit_and,mask_bit,decide_eq_true cut,decide_eq_true seen,
        decide_eq_false early,Bool.false_and,Bool.or_false,Bool.and_true,Bool.true_and]
      cases low.testBit i <;> cases high.testBit (i-s) <;> decide
    · have early : ¬h≤ i := by omega
      simp [A,Nat.testBit_and,mask_bit,cut,seen,early]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen,needed i seen]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen]
  have dis (i : ℕ) (lo : A.testBit i=true) : (D <<< s).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases seen : s≤ i
    · simp [seen,needed i seen,lo]
    · simp [seen]
  rw [eq,pop_separate _ _ dis,pop_shift]

end PrimeFourthWindows.SplitCount

namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide

abbrev Block := ℕ×ℕ
def probe (s : ℕ) (v : Block) (i : ℕ) := if i < s then v.1.testBit i else v.2.testBit (i-s)
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
def upperMove (s w d : ℕ) (v : Block) :=
  if s ≤ d then move w (d-s) v.1 else
    unionWord (capWord ((capWord v.1 s) >>> (s-d)) w) (move w d v.2)
def blockStep (s w d : ℕ) (a v : Block) : Block :=
  (unionWord a.1 (move s d v.1),unionWord a.2 (upperMove s w d v))

theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]

theorem step_bit (s w d : ℕ) (a v : Block) (i : ℕ) (small : i < s+w) (half : w ≤ s) :
    probe s (blockStep s w d a v) i=(probe s a i || (decide (d ≤ i) && probe s v (i-d))) := by
  by_cases first : i < s
  · have left : i-d < s := by omega
    simp only [probe,if_pos first,if_pos left,blockStep,unionWord_eq,Nat.testBit_or,move_bit _ _ _ _ first]
  · have ix : i-s < w := by omega
    simp only [probe,if_neg first,blockStep,unionWord_eq,Nat.testBit_or]
    congr 1
    unfold upperMove
    by_cases big : s ≤ d
    · rw [if_pos big,move_bit _ _ _ _ ix,if_pos (by omega : i-d < s),show i-s-(d-s)=i-d by omega]
      have same : (d-s ≤ i-s) ↔ d ≤ i := by omega
      simp only [same]
    · rw [if_neg big,unionWord_eq,Nat.testBit_or,cap_bit,Nat.testBit_shiftRight,cap_bit,move_bit _ _ _ _ ix]
      have base : s-d+(i-s)=i-d := by omega
      rw [base]
      by_cases clear : i-d < s
      · simp [clear,ix,show ¬d ≤ i-s by omega,show d ≤ i by omega]
      · simp [clear,ix,show d ≤ i-s by omega,show d ≤ i by omega,show i-s-d=i-d-s by omega]

def table (s w K : ℕ) (ds : List ℕ) : List Block :=
  ds.foldr (fun d old => old.zipWith (blockStep s w d) ((0,0)::old)) ((1,0)::List.replicate K (0,0))
theorem table_size (s w K : ℕ) (ds : List ℕ) : (table s w K ds).length=K+1 := by
  induction ds with
  | nil => simp [table]
  | cons d ds ih => change (List.zipWith _ (table s w K ds) (_::table s w K ds)).length=_;simp [ih]

theorem table_bit {s w K k i : ℕ} (sp : 0 < s) (half : w ≤ s) (small : i < s+w) (size : k ≤ K) (ds : List ℕ) :
    probe s ((table s w K ds)[k]?.getD (0,0)) i=(whole ds k).testBit i := by
  induction ds generalizing k i with
  | nil =>
    cases k with
    | zero =>
      by_cases h : i < s
      · simp [table,whole,probe,h]
      · have z : (1:ℕ).testBit i=false := Bool.eq_false_iff.mpr (fun t => (by omega : i≠0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp t))
        simp [table,whole,probe,h,z]
    | succ k => simp [table,whole,probe,List.getElem?_replicate,show k < K by omega]
  | cons d ds ih =>
    let old := table s w K ds
    have l : old.length=K+1 := table_size _ _ _ _
    change probe s ((old.zipWith (blockStep s w d) ((0,0)::old))[k]?.getD (0,0)) i=_
    rw [List.getElem?_eq_getElem (by simp [l];omega),Option.getD_some,List.getElem_zipWith]
    rw [step_bit _ _ _ _ _ _ small half]
    have eq (j : ℕ) (hj : j ≤ K) (t : ℕ) (ht : t < s+w) : probe s old[j] t=(whole ds j).testBit t := by
      have e := ih ht hj
      change probe s (old[j]?.getD (0,0)) t=_ at e
      rwa [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
    rw [eq _ size _ small]
    cases k with
    | zero => simp [whole,probe]
    | succ k =>
      simp only [List.getElem_cons_succ,whole,Nat.testBit_or,Nat.testBit_shiftLeft]
      rw [eq _ (by omega) _ (by omega)]
end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand

theorem cap_fit (x w : ℕ) : capWord x w < 2^w := by
  rw [cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthWindows
def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]
end PrimeFourthUniversal.Cross.Top

namespace PrimeFourthCover.Moving
abbrev Word := ℕ×ℕ
def Mem (v : Word) (q : ℕ) := v.1 ≤ q ∧ q < v.1+v.2
def inside (a b : Word) := decide (a.2=0 ∨ (b.1≤a.1 ∧ a.1+a.2≤b.1+b.2))
def meet (a b : Word) : Word := (max a.1 b.1,min (a.1+a.2) (b.1+b.2)-max a.1 b.1)
def translated (d : ℕ) (a : Word) : Word := (a.1+d,a.2)
def link (d : ℕ) (oldSpace oldWin newSpace newWin : Word) :=
  inside (translated d oldSpace) newSpace &&
  inside (meet (translated d oldSpace) newWin) (translated d oldWin)

private theorem inside_sound {a b : Word} (h : inside a b=true) {q : ℕ} (v : Mem a q) : Mem b q := by
  have test := of_decide_eq_true h
  unfold Mem at *
  omega
private theorem link_sound {d q : ℕ} {a w b v : Word} (h : link d a w b v=true)
    (src : Mem a q) : Mem b (q+d) ∧ (Mem v (q+d) → Mem w q) := by
  obtain ⟨whole,win⟩ := Bool.and_eq_true_iff.mp h
  have in_ : Mem (translated d a) (q+d) := by simp only [Mem,translated] at *;omega
  refine ⟨inside_sound whole in_,fun dst => ?_⟩
  have middle : Mem (meet (translated d a) v) (q+d) := by simp only [Mem,meet,translated] at *;omega
  have pre := inside_sound win middle
  simp only [Mem,translated] at *;omega
end PrimeFourthCover.Moving

namespace PrimeFourthUniversal.Cross.Project
def width (M c r : ℕ) := (c+(M-1)-r)/M
def previous (M d r : ℕ) := (r+M-d%M)%M
def shift (M d r : ℕ) := (d+previous M d r)/M
private theorem split {M d r : ℕ} (pos : 0<M) (rlt : r<M) :
    previous M d r<M ∧ d+previous M d r=M*shift M d r+r := by
  have h:=Nat.mod_lt d pos
  have id:=Nat.mod_add_div d M
  by_cases le : d%M≤r
  · have pre : previous M d r=r-d%M := by
      unfold previous
      rw [show r+M-d%M=(r-d%M)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have sum : d+previous M d r=r+M*(d/M) := by omega
    have sh : shift M d r=d/M := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩
  · have pre : previous M d r=r+M-d%M := Nat.mod_eq_of_lt (by omega)
    have sum : d+previous M d r=r+M*(d/M+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    have sh : shift M d r=d/M+1 := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩

theorem width_iff {M c r i : ℕ} (pos : 0<M) (rlt : r<M) : i < width M c r ↔ M*i+r<c := by
  change i < (c+(M-1)-r)/M ↔ _
  rw [show i < (c+(M-1)-r)/M ↔ i+1 ≤ (c+(M-1)-r)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
  omega
end PrimeFourthUniversal.Cross.Project

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthCover.Moving
abbrev Box := ℕ×ℕ
abbrev Layer := List Box
abbrev Edge := ℕ×ℕ×ℕ
abbrev Circuit := List Edge
def select (v : Layer) (j : ℕ) : Box := v[j]?.getD (0,0)
def val (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0
def test (b : Box) (q : ℕ) := decide (b.1≤q ∧ q<b.1+b.2)
def pull (b : Box) (x q : ℕ) := decide (b.1≤q) && x.testBit (q-b.1)
def Enc (state : List ℕ) (raw : ℕ→ℕ→Bool) (space win : Layer) :=
  ∀ j q,(raw j q=true → Mem (select space j) q) ∧
    pull (select win j) (val state j) q=(test (select win j) q && raw j q)
def gate (parent : ℕ→ℕ→Bool) (e : Edge) (q : ℕ) :=
  parent e.1 q || (decide (e.2.2≤q) && parent e.2.1 (q-e.2.2))
def rawNext (cs : Circuit) (parent : ℕ→ℕ→Bool) (j q : ℕ) :=
  (cs[j]?.map (fun e=>gate parent e q)).getD false
def read (target old : Box) (d x : ℕ) := Top.inject target.1 target.2 (old.1+d) x
private theorem source {a b w v : Box} {d q x : ℕ} {f : ℕ→Bool}
    (agree : ∀ i,(f i=true → Mem a i) ∧ pull w x i=(test w i && f i))
    (valid : link d a w b v=true) (inside : Mem v q) :
    (read v w d x).testBit (q-v.1)=(decide (d≤q) && f (q-d)) := by
  have bounds : v.1≤q ∧ q<v.1+v.2 := inside
  rw [read,PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),Nat.add_sub_of_le bounds.1]
  by_cases available : d≤q
  · have id : q-d+d=q := Nat.sub_add_cancel available
    have eq : (decide (w.1+d≤q) && x.testBit (q-(w.1+d)))=pull w x (q-d) := by
      simp only [pull,show w.1≤q-d ↔ w.1+d≤q by omega,show q-(w.1+d)=q-d-w.1 by omega]
    rw [eq,(agree _).2,decide_eq_true available,Bool.true_and]
    cases h : f (q-d)
    · simp
    · have hit:=((PrimeFourthCover.Moving.link_sound valid ((agree _).1 h)).2 (by rw [id];exact inside))
      simp [test,show w.1≤q-d ∧ q-d<w.1+w.2 from hit]
  · simp [available,show ¬w.1+d≤q by omega]

def hull (a b : Box) : Box :=
  if a.2=0 then b else if b.2=0 then a else (min a.1 b.1,max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
def backShift (d : ℕ) (w : Box) : Box := (w.1-d,w.1+w.2-d-(w.1-d))
def circuit (K M d : ℕ) : Circuit :=
  let size:=(K+1)*M
  (List.range size).map fun x =>
    (x,if x/M=0 then size else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
def root : Layer := [(0,1)]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthChunks PrimeFourthCover.Moving
def model (K M : ℕ) (ds : List ℕ) (j q : ℕ) :=
  if j<(K+1)*M then (whole ds (j/M)).testBit (M*q+j%M) else false

private theorem shift_bit {M d r : ℕ} (mp : 0<M) (rp : r<M) (y i : ℕ) :
    (y <<< d).testBit (M*i+r)=
      (decide (Project.shift M d r ≤ i) && y.testBit (M*(i-Project.shift M d r)+Project.previous M d r)) := by
  obtain ⟨lt_,eq⟩:=PrimeFourthUniversal.Cross.Project.split (d:=d) mp rp
  rw [Nat.testBit_shiftLeft]
  by_cases fits : Project.shift M d r ≤ i
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
    have mul : M*i=M*Project.shift M d r+M*z := by rw [hz,Nat.mul_add]
    simp [fits,show d≤M*i+r by omega,show i-Project.shift M d r=z by omega,show M*i+r-d=M*z+Project.previous M d r by omega]
  · have lower : i+1 ≤ Project.shift M d r := by omega
    have mul:=Nat.mul_le_mul_left M lower
    rw [Nat.mul_add,Nat.mul_one] at mul
    simp [fits,show ¬d≤M*i+r by omega]

theorem circuit_model (K M d : ℕ) (mp : 0<M) (ds : List ℕ) :
    rawNext (circuit K M d) (model K M ds)=model K M (d::ds) := by
  funext x i
  let n:=(K+1)*M
  by_cases in_ : x<n
  · have valid : x<(K+1)*M := in_
    have hr : x%M<M := Nat.mod_lt _ mp
    let j:=x/M
    let r:=x%M
    have jl : j<K+1 := (Nat.div_lt_iff_lt_mul mp).mpr in_
    have pre:= (PrimeFourthUniversal.Cross.Project.split (d:=d) mp hr).1
    change Project.previous M d r<M at pre
    have at_ : (circuit K M d)[x]?=some (x,if j=0 then n else (j-1)*M+Project.previous M d r,Project.shift M d r) := by
      simp [circuit,List.getElem?_range,in_,n,j,r] at *
    simp only [rawNext,at_,Option.map_some,Option.getD_some,gate]
    change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds _ (i-Project.shift M d r)))=_
    by_cases z : j=0
    · simp only [if_pos z,model,if_pos valid,show ¬n<(K+1)*M by exact Nat.lt_irrefl _,if_false,Bool.and_false,Bool.or_false]
      change (whole ds j).testBit (M*i+r)=(whole (d::ds) j).testBit (M*i+r)
      rw [z];rfl
    · let u:=(j-1)*M+Project.previous M d r
      have ch : u<n := by
        change (j-1)*M+Project.previous M d r<(K+1)*M
        have ord:=Nat.mul_le_mul_right M (show j≤K+1 by omega)
        have id : (j-1)*M+M=j*M := by rw [←Nat.succ_mul,show (j-1).succ=j from Nat.sub_add_cancel (Nat.pos_of_ne_zero z)]
        omega
      have div : u/M=j-1 := by dsimp [u];rw [Nat.add_comm,Nat.mul_comm (j-1),Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt pre,Nat.zero_add]
      have mod : u%M=Project.previous M d r := by simp [u,Nat.add_mod,Nat.mod_eq_of_lt pre]
      rw [if_neg z]
      change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds u (i-Project.shift M d r)))=model K M (d::ds) x i
      have cu : u<(K+1)*M := ch
      simp only [model,if_pos valid,if_pos cu,div,mod]
      change ((whole ds j).testBit (M*i+r) || decide (Project.shift M d r ≤ i) && (whole ds (j-1)).testBit (M*(i-Project.shift M d r)+Project.previous M d r))=
        (whole (d::ds) j).testBit (M*i+r)
      generalize h : j=t at *
      cases t with
      | zero => contradiction
      | succ t =>
        simp only [whole,Nat.add_one_sub_one,Nat.testBit_or]
        rw [shift_bit (d:=d) (r:=r) mp hr]
  · have off : (circuit K M d)[x]?=none := List.getElem?_eq_none (by simp [circuit];omega)
    simp [rawNext,off,model,in_,n] at *

theorem initial (K M : ℕ) (mp : 0<M) : Enc [1] (model K M []) root root := by
  have eq (x q : ℕ) : model K M [] x q=decide (x=0 ∧ q=0) := by
    apply Bool.eq_iff_iff.mpr
    by_cases valid : x<(K+1)*M
    · simp only [model,if_pos valid,whole,decide_eq_true_eq]
      by_cases zero : x/M=0
      · simp only [if_pos zero,Nat.testBit_one_eq_true_iff_self_eq_zero]
        have rep:=Nat.div_add_mod x M
        have nz:=Nat.ne_of_gt mp
        simp [zero] at rep
        constructor
        · intro e
          have mq : M*q=0 := by omega
          have qq:= (Nat.mul_eq_zero.mp mq).resolve_left nz
          exact ⟨by omega,qq⟩
        · rintro ⟨rfl,rfl⟩;simp
      · simp only [if_neg zero,Nat.zero_testBit,Bool.false_eq_true,false_iff,not_and]
        intro h;subst x;simp at zero
    · have x0 : x≠0 := by intro bad;subst x;exact valid (Nat.mul_pos (Nat.succ_pos _) mp)
      simp [model,valid,x0]
  intro j q
  rw [eq]
  cases j with
  | zero =>
    cases q with
    | zero => simp [select,root,Mem,pull,test,val]
    | succ q => simp [select,root,Mem,pull,test,val];apply Bool.eq_false_iff.mpr; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ j => simp [select,root,Mem,pull,test,val]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
private theorem floor_eq {M L t : ℕ} (mp : 0<M) (lt_ : t<M) :
    Project.width M L ((L+t)%M)=(L+t)/M := by
  let r:=(L+t)%M
  let a:=(L+t)/M
  have rp : r<M := Nat.mod_lt _ mp
  have decomp : r+M*a=L+t := Nat.mod_add_div _ _
  change Project.width M L r=a
  apply le_antisymm
  · by_contra! ne
    have z:=(Project.width_iff mp rp).mp ne
    omega
  · by_contra! ne
    have z : ¬M*(Project.width M L r)+r<L := by
      intro bad;exact Nat.lt_irrefl _ ((Project.width_iff mp rp).mpr bad)
    have e:=Nat.mul_le_mul_left M (show Project.width M L r+1≤a by exact ne)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide
def Describes (K M L R r w : ℕ) := ∀ i,w.testBit i =
    (decide (i<Project.width M R r-Project.width M L r) &&
    (whole FullCountInput.inputs.reverse K).testBit (M*(Project.width M L r+i)+r))

theorem fits {K M L R r w : ℕ} (s : Describes K M L R r w) : w < 2^(Project.width M R r-Project.width M L r) := by
  have eq : capWord w (Project.width M R r-Project.width M L r)=w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<Project.width M R r-Project.width M L r
    · simp [cap_bit,inside]
    · simp [cap_bit,inside,s i]
  rw [←eq]
  exact cap_fit _ _
end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthChunks PrimeFourthCover.Moving

def support (K d : ℕ) (s : Layer) : Layer :=
  let a:=s.toArray
  (List.range (K+1)).map fun j=>
    if j=0 then (a[j]?.getD (0,0)) else hull (a[j]?.getD (0,0)) (translated d (a[j-1]?.getD (0,0)))

def Bounds (K : ℕ) (ds : List ℕ) (s : Layer) :=
  ∀ j ≤ K,∀ q,(whole ds j).testBit q=true → Mem (select s j) q

private theorem in_hull {a b : Box} {i : ℕ} (h : Mem a i ∨ Mem b i) : Mem (hull a b) i := by
  by_cases za : a.2=0
  · rw [hull,if_pos za]
    rcases h with h|h
    · unfold Mem at h;omega
    · exact h
  by_cases zb : b.2=0
  · rw [hull,if_neg za,if_pos zb]
    rcases h with h|h
    · exact h
    · unfold Mem at h;omega
  · rw [hull,if_neg za,if_neg zb]
    change min a.1 b.1 ≤ i ∧ i < min a.1 b.1+(max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
    unfold Mem at h;omega

theorem root_bound (K : ℕ) : Bounds K [] root := by
  intro j _ q h
  cases j with
  | zero=>simp [whole,Nat.testBit_one_eq_true_iff_self_eq_zero] at h;subst q;change 0 ≤ 0 ∧ 0 < 1;decide
  | succ j=>simp [whole] at h

theorem progress {K : ℕ} {ds : List ℕ} {s : Layer} (d : ℕ) (bound : Bounds K ds s) : Bounds K (d::ds) (support K d s) := by
  intro j hj q h
  have member : j < K+1 := by omega
  simp only [select,support,List.getElem?_map,List.getElem?_range,member,decide_true,Option.map_some,Option.getD_some,
    List.getElem?_toArray,if_pos] 
  cases j with
  | zero=>
    simpa [select] using bound 0 (by omega) q h
  | succ j=>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    apply in_hull
    simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with left|⟨lo,right⟩
    · exact Or.inl (bound _ hj q left)
    · have z:=bound j (by omega) (q-d) right
      right
      change (select s j).1+d ≤ q ∧ q < (select s j).1+d+(select s j).2
      unfold Mem at z
      omega

def projection (M r : ℕ) (s : Box) : Box :=
  (Project.width M s.1 r,Project.width M (s.1+s.2) r-Project.width M s.1 r)

theorem project_bound {M r q : ℕ} {s : Box} (mp : 0 < M) (rp : r < M) (h : Mem s (M*q+r)) :
    Mem (projection M r s) q := by
  have top := (Project.width_iff mp rp).mpr h.2
  have bot : Project.width M s.1 r ≤ q := by
    by_contra! low
    exact (not_lt_of_ge h.1) ((Project.width_iff mp rp).mp low)
  unfold Mem projection
  omega
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

abbrev Meta := ℕ×Box
abbrev Item := Meta×ℕ
abbrev Note := Meta×ℕ×ℕ
def absent : Item := ((0,(0,0)),0)
def metaBox (M : ℕ) (s : Layer) (x : ℕ) : Box := projection M (x%M) (select s (x/M))
def Reliable (K M : ℕ) (ds : List ℕ) (v : Item) :=
  ∀ q,pull v.1.2 v.2 q=(test v.1.2 q && model K M ds v.1.1 q)
def Good (K M : ℕ) (ds : List ℕ) (st : List Item) := ∀ v∈st,Reliable K M ds v
def pick (st : List Item) (i : ℕ) : Item := ((absent::st).toArray[i]?).getD absent

theorem fallback (K M : ℕ) (ds : List ℕ) : Reliable K M ds absent := by
  intro q;simp [absent,pull,test]
theorem selected {K M : ℕ} {ds : List ℕ} {st : List Item} (h : Good K M ds st) (i : ℕ) :
    Reliable K M ds (pick st i) := by
  unfold pick
  rw [List.getElem?_toArray]
  cases eq : (absent::st)[i]? with
  | none=>exact fallback K M ds
  | some a=>
    have member:=List.mem_of_getElem? eq
    rcases List.mem_cons.mp member with rfl|mem
    · exact fallback K M ds
    · exact h _ mem

def permitted (d : ℕ) (span box target : Box) :=
  inside (meet (translated d span) target) (translated d box)

private theorem subset_self (s : Box) : inside s s=true := by simp [inside]

theorem correct_input {K M : ℕ} {ds : List ℕ} {s : Layer} (mp : 0 < M) (bound : Bounds K ds s)
    {x d : ℕ} {v : Item} (rel : Reliable K M ds v) (id : v.1.2.2=0 ∨ v.1.1=x)
    (empty : v.1.2.2=0 → v.2=0)
    {dst : Box} (pass : permitted d (metaBox M s x) v.1.2 dst=true)
    {q : ℕ} (inside_ : Mem dst q) :
    (read dst v.1.2 d v.2).testBit (q-dst.1) =
      (decide (d≤q) && model K M ds x (q-d)) := by
  apply PrimeFourthUniversal.Cross.Net.source (a:=metaBox M s x) (b:=translated d (metaBox M s x)) _ _ inside_
  · intro i
    constructor
    · intro hit
      by_cases good : x<(K+1)*M
      · have j : x/M≤K := by
          have h:=(Nat.div_lt_iff_lt_mul mp).mpr good
          omega
        apply project_bound mp (Nat.mod_lt _ mp)
        exact bound _ j _ (by simpa [model,good] using hit)
      · simp [model,good] at hit
    · rcases id with zero|fixed
      · simp [pull,test,zero,empty zero]
      · rw [←fixed];exact rel i
  · exact Bool.and_eq_true_iff.mpr ⟨subset_self _,pass⟩

def labelOK (v : Meta) (x : ℕ) := decide (v.2.2=0 ∨ v.1=x)
def edge (K M d x : ℕ) : Edge :=
  (x,if x/M=0 then (K+1)*M else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
theorem at_edge {K M d x : ℕ} (valid : x<(K+1)*M) : (circuit K M d)[x]?=some (edge K M d x) := by
  simp [circuit,edge,List.getElem?_range,valid]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

private theorem indexed {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (i : ℕ) :
    v.2.testBit i=(decide (i<v.1.2.2) && model K M ds v.1.1 (v.1.2.1+i)) := by
  simpa [pull,test] using h (v.1.2.1+i)
private theorem zero {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (em : v.1.2.2=0) :
    v.2=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [indexed h,em]

def allowed (K M d : ℕ) (s : Layer) (dest a b : Meta) :=
  let e:=edge K M d dest.1
  decide (dest.1<(K+1)*M) && labelOK a e.1 && labelOK b e.2.1 &&
    permitted 0 (metaBox M s e.1) a.2 dest.2 &&
    permitted e.2.2 (metaBox M s e.2.1) b.2 dest.2

def update (K M d : ℕ) (dst : Meta) (a b : Item) : Item :=
  let e:=edge K M d dst.1
  (dst,capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2)

theorem update_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {dst : Meta} {a b : Item}
    (mp : 0<M) (bound : Bounds K ds s) (ha : Reliable K M ds a) (hb : Reliable K M ds b)
    (ok : allowed K M d s dst a.1 b.1=true) : Reliable K M (d::ds) (update K M d dst a b) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,labelOK] at ok
  obtain ⟨⟨⟨⟨inside_,la⟩,lb⟩,pa⟩,pb⟩:=ok
  intro q
  let e:=edge K M d dst.1
  have eq:=congrFun (congrFun (circuit_model K M d mp ds) dst.1) q
  simp only [rawNext,at_edge inside_,Option.map_some,Option.getD_some,gate] at eq
  change pull dst.2 (capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2) q=_
  by_cases left : dst.2.1≤q
  · simp only [pull,decide_eq_true left,Bool.true_and,cap_bit,unionWord_eq,Nat.testBit_or]
    by_cases right : q<dst.2.1+dst.2.2
    · have mem : Mem dst.2 q:=⟨left,right⟩
      have l:=correct_input mp bound ha la (zero ha) pa mem
      have r:=correct_input mp bound hb lb (zero hb) pb mem
      simp only [Nat.zero_le,decide_true,Bool.true_and,Nat.sub_zero] at l
      change ( _ && decide (q-dst.2.1<dst.2.2))=(test dst.2 q && model K M (d::ds) dst.1 q)
      rw [l,r,decide_eq_true (show q-dst.2.1<dst.2.2 by omega),Bool.and_true,show test dst.2 q=true from decide_eq_true ⟨left,right⟩,Bool.true_and,←eq]
    · have out : ¬q-dst.2.1<dst.2.2 := by omega
      simp [test,out,right,update]
  · simp [pull,test,left,update]

def previous (st : List Item) := (absent::st).toArray
def valueAt (st : Array Item) (j : ℕ) := st[j]?.getD absent
def execute (K M d : ℕ) (st : List Item) (ops : List Note) :=
  let a:=previous st
  ops.map fun z=>update K M d z.1 (valueAt a z.2.1) (valueAt a z.2.2)

def checkNotes (K M d : ℕ) (s : Layer) (old : List Meta) (ops : List Note) :=
  let a:=(absent.1::old).toArray
  ops.all fun z=>allowed K M d s z.1 (a[z.2.1]?.getD absent.1) (a[z.2.2]?.getD absent.1)

private theorem correspondence (st : List Item) (i : ℕ) :
    (pick st i).1=((absent.1::st.map Prod.fst).toArray[i]?.getD absent.1) := by
  simp only [pick,List.getElem?_toArray]
  rw [←List.map_cons (f:=Prod.fst),List.getElem?_map]
  cases (absent::st)[i]? <;> rfl

theorem new_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {st : List Item} {ops : List Note}
    (mp : 0<M) (bound : Bounds K ds s) (before : Good K M ds st)
    (ok : checkNotes K M d s (st.map Prod.fst) ops=true) : Good K M (d::ds) (execute K M d st ops) := by
  intro v mem
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp mem
  have ck:=List.all_eq_true.mp ok _ zm
  change allowed K M d s z.1 _ _=true at ck
  rw [←correspondence,←correspondence] at ck
  exact update_good mp bound (selected before _) (selected before _) ck

theorem output_meta (K M d : ℕ) (st : List Item) (ops : List Note) :
    (execute K M d st ops).map Prod.fst=ops.map Prod.fst := by simp [execute,update,List.map_map,Function.comp_def]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks
abbrev Round := ℕ×List Note

def start : List Item := [((0,(0,1)),1)]
def eval (K M : ℕ) : List Round → List Item → List Item
  | [],st=>st
  | (d,ops)::ds,st=>eval K M ds (execute K M d st ops)

def audit (K M : ℕ) : List Round → Layer → List Meta → Bool
  | [],_,_=>true
  | (d,ops)::ds,s,old=>checkNotes K M d s old ops && audit K M ds (support K d s) (ops.map Prod.fst)

theorem audit_sound {K M : ℕ} (mp : 0<M) (xs : List Round) {s : Layer} {ds : List ℕ} {st : List Item}
    (h : Bounds K ds s) (g : Good K M ds st) (ok : audit K M xs s (st.map Prod.fst)=true) :
    Good K M ((xs.map Prod.fst).reverse++ds) (eval K M xs st) := by
  induction xs generalizing s ds st with
  | nil=>simpa [eval] using g
  | cons u us ih=>
    obtain ⟨d,ops⟩:=u
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    have rest:=ih (progress d h) (new_good mp h g a) (by rwa [output_meta])
    simpa [eval,List.reverse_cons,List.append_assoc] using rest

private theorem initial_good (K M : ℕ) (mp : 0<M) : Good K M [] start := by
  intro v hv
  simp only [start,List.mem_singleton] at hv
  subst v
  intro q
  exact (initial K M mp 0 q).2

def result (K M : ℕ) (xs : List Round) : Item := (eval K M xs start).headD absent

private theorem final_good {K M : ℕ} (mp : 0<M) (xs : List Round) (ok : audit K M xs root (start.map Prod.fst)=true) :
    Reliable K M (xs.map Prod.fst).reverse (result K M xs) := by
  have all:=audit_sound mp xs (root_bound K) (initial_good K M mp) ok
  rw [List.append_nil] at all
  unfold result
  cases e : eval K M xs start with
  | nil=>exact fallback _ _ _
  | cons a as=>exact all a (by simp [e])

def lastMeta : List Round → Meta
  | []=>((0,(0,1)):Meta)
  | xs=>((xs.getLast?.map Prod.snd).getD []).head?.map Prod.fst |>.getD absent.1

theorem meta_end {K M : ℕ} (xs : List Round) (st : List Item) :
    (eval K M xs st).map Prod.fst =
      (xs.getLast?.map (fun u=>(u.2.map Prod.fst))).getD (st.map Prod.fst) := by
  induction xs generalizing st with
  | nil=>rfl
  | cons u us ih=>
    rcases u with ⟨d,ops⟩
    simp only [eval,ih,output_meta]
    cases us <;> rfl

private theorem head_meta (st : List Item) : (st.headD absent).1=(st.map Prod.fst).headD absent.1 := by cases st <;> rfl

theorem read_result {K M L R r : ℕ} {xs : List Round} (mp : 0<M) (rp : r<M)
    (weights : xs.map Prod.fst=FullCountInput.inputs)
    (ok : audit K M xs root (start.map Prod.fst)=true)
    (tail : ((xs.getLast?.map (fun u=>u.2.map Prod.fst)).getD (start.map Prod.fst)).headD absent.1 =
      (K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r))) :
    Segment.Describes K M L R r (result K M xs).2 := by
  have good:=final_good mp xs ok
  have m : (result K M xs).1=(K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r)) := by
    rw [result,head_meta,meta_end,tail]
  rw [weights] at good
  intro i
  let off:=Project.width M L r
  have e:=good (off+i)
  simp only [m] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  simpa [pull,test,off,model,idx,dv,md] using e
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Segment
open Finset PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide PrimeFourthChunks PrimeFourthBand
open scoped Classical

theorem card_model {w len : ℕ} {P : ℕ→Prop} (fit : w<2^len) (size : len<4294967295)
    (matches_ : ∀ i<len,w.testBit i=true ↔ P i) :
    ((range len).filter P).card=ones len w := by
  have eq : (range len).filter P=bits w := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,mem_bits]
    constructor
    · rintro ⟨hi,h⟩;exact (matches_ i hi).mpr h
    · intro lit
      have inside_ : i<len := by
        by_contra! out
        have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
        rw [zero] at lit
        contradiction
      exact ⟨inside_,(matches_ i inside_).mp lit⟩
  rw [eq,card_bits,ones_eq _ _ fit size]

theorem pair_rep {Q j k r : ℕ} (lt : r<240) (lim : 240*Q+r≤340250525752)
    (opts : options r=[(j,0),(k,0)]) :
    OMA.S_oeis_a121571.Rep (240*Q+r) ↔
      (whole FullCountInput.inputs.reverse j).testBit Q=true ∨ (whole FullCountInput.inputs.reverse k).testBit Q=true := by
  rw [option_whole lt lim,opts,FullCountInput.same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,yes⟩
    · exact Or.inl (by simpa using yes)
    · exact Or.inr (by simpa using yes)
  · rintro (yes|yes)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using yes⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using yes⟩

theorem class_count {L R M t j k r a b len : ℕ} (mp : 0<M) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (lenEq : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=len)
    (bounds : ∀ i<len,240*(L+(M*i+t))+r≤340250525752) (rp : r<240)
    (opts : options r=[(j,0),(k,0)]) (size : len<4294967295) :
    ((range len).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(L+(M*i+t))+r))).card=ones len (unionWord a b) := by
  have fit : unionWord a b<2^len := by
    rw [unionWord_eq,←lenEq];exact Nat.or_lt_two_pow (fits sa) (fits sb)
  apply card_model fit size
  intro i hi
  have hz:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
  have value:=Nat.mod_add_div (L+t) M
  have id : M*(Project.width M L ((L+t)%M)+i)+(L+t)%M=L+(M*i+t) := by rw [Nat.mul_add,hz];omega
  rw [unionWord_eq,Nat.testBit_or,sa i,sb i,lenEq,decide_eq_true hi,Bool.true_and,id,Bool.or_eq_true,pair_rep rp (bounds i hi) opts]
  simp

end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
private def extSize : ℕ→ℕ→ℕ×ℕ
  | 0,s=>(0,s)
  | n+1,s=>
    let b:=s%256
    if b=255 then let (more,t):=extSize n (s>>>8);(255+more,t) else (b,s>>>8)
private def extra (n s:ℕ):ℕ×ℕ:=
  if n<15 then (n,s) else let (m,t):=extSize 512 s;(15+m,t)
private def repeatBytes (s bytes needed:ℕ):ℕ:=
  let low:=2^(8*needed)
  if needed≤bytes then s%low else
    let radix:=2^(8*bytes)
    (s*((radix^((needed+bytes-1)/bytes)-1)/(radix-1)))%low
private def unpackTokens : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,_,out=>out
  | n+1,s,pos,out=>
    let token:=s%256
    let (lit,rest):=extra (token/16) (s>>>8)
    let shift:=8*lit
    let payload:=out+((rest%2^shift)<<<(8*pos))
    let cur:=pos+lit
    if n=0 then payload else
      let after:=rest>>>shift
      let offset:=after%65536
      let (len,next):=extra (token%16) (after>>>16)
      let m:=len+4
      let copied:=repeatBytes (payload>>>(8*(cur-offset))) offset m
      unpackTokens n next (cur+m) (payload+(copied<<<(8*cur)))
def unpackLZ4 (tokens s:ℕ):ℕ:=unpackTokens tokens s 0 0
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def varint : ℕ→ℕ→ℕ×ℕ
  | 0,s=>(s%128,s>>>8)
  | k+1,s=>let x:=s%256; if x<128 then (x,s>>>8) else
      let (v,rest):=varint k (s>>>8);(x%128+128*v,rest)
private def deltaList : ℕ→ℕ→ℕ→List ℕ×ℕ
  | 0,s,_=>([],s)
  | k+1,s,old=>
    let (d,t):=varint 6 s
    let v:=if d%2=0 then old+d/2 else old-(d/2+1)
    let (xs,rest):=deltaList k t v
    (v::xs,rest)
private def combineNotes : List ℕ→List ℕ→List ℕ→List ℕ→List ℕ→List Note
  | x::xs,l::ls,n::ns,a::as_,b::bs=>((x,(l,n)),a,b)::combineNotes xs ls ns as_ bs
  | _,_,_,_,_=>[]
private def parseRows : ℕ→ℕ→List (List Note)
  | 0,_=>[]
  | k+1,s=>
    let (n,t):=varint 5 s
    let (xs,t):=deltaList n t 0
    let (lo,t):=deltaList n t 0
    let (len,t):=deltaList n t 0
    let (a,t):=deltaList n t 0
    let (b,t):=deltaList n t 0
    combineNotes xs lo len a b :: parseRows k t
def unpackRounds (rows tokens data:ℕ):List (List Note):=parseRows rows (unpackLZ4 tokens data)
end PrimeFourthUniversal.Cross.Net.Local
/-! Partition the last 87,066,394 quotient indices by their remainder modulo 13. Each child gives an exact subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
private theorem residues (P : ℕ→Prop) (M len : ℕ) (pos : 0<M) :
    ((range len).filter P).card=∑ t∈range M,((range ((len+(M-1)-t)/M)).filter (fun i=>P (M*i+t))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun q : ℕ=>q%M) (t:=range M) (fun q _=>mem_range.mpr (Nat.mod_lt _ pos))]
  apply sum_congr rfl
  intro t ht
  have tr:=mem_range.mp ht
  have widths (i : ℕ) : i<(len+(M-1)-t)/M ↔ M*i+t<len := by
    rw [show i<(len+(M-1)-t)/M ↔ i+1≤(len+(M-1)-t)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
    omega
  apply card_bij (fun x _=>x/M)
  · intro x hx
    obtain ⟨mem,mod⟩:=mem_filter.mp hx
    obtain ⟨within,yes⟩:=mem_filter.mp mem
    have xl:=mem_range.mp within
    have ident:=Nat.mod_add_div x M
    have bnd:x/M<(len+(M-1)-t)/M := by
      apply (widths _).mpr
      omega
    exact mem_filter.mpr ⟨mem_range.mpr bnd,by rwa [show M*(x/M)+t=x by omega]⟩
  · intro x hx y hy eq
    have mx:=(mem_filter.mp hx).2
    have my:=(mem_filter.mp hy).2
    have a:=Nat.mod_add_div x M
    have b:=Nat.mod_add_div y M
    rw [eq] at a;omega
  · intro i hi
    obtain ⟨lim,yes⟩:=mem_filter.mp hi
    have cap:=mem_range.mp lim
    have within := (widths i).mp cap
    refine ⟨M*i+t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr within,yes⟩,?_⟩,?_⟩
    · simp [Nat.add_mod,Nat.mod_eq_of_lt tr]
    · rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt tr,Nat.zero_add]

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card = 19964902

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card = 19949951

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card = 19928777

def H4 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card + ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card + ((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card = 26556082

private theorem collect13 (C : ℕ→ℕ)
    (h1 : C 0+C 1+C 2=19964902)
    (h2 : C 3+C 4+C 5=19949951)
    (h3 : C 6+C 7+C 8=19928777)
    (h4 : C 9+C 10+C 11+C 12=26556082)
    : (∑ t∈range 13,C t)=86399712 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4
  let C := fun t : ℕ=>((range ((87066394+12-t)/13)).filter (fun j=>Rep (240*(1330644130+(13*j+t))+87))).card
  have summed:=collect13 C h1 h2 h3 h4
  exact (residues (fun i=>Rep (240*(1330644130+i)+87)) 13 87066394 (by decide)).trans summed
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card=6626818

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card=6655156

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card=6682928

private theorem add_counts {v0 v1 v2 : ℕ} (p0 : v0=6626818) (p1 : v1=6655156) (p2 : v2=6682928) : v0+v1+v2=19964902 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3
  exact add_counts (v0:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card) (v1:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card) (v2:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q0:List Round:=FullCountInput.inputs.zip (unpackRounds 32 199 0x2180d0202504100e70a96943f00f3b81301de011100f5881100e70ecdb637008713a4ac38a00c9806aff23f00e70a96b231001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f000906b0903100e70a96d63502b50bc2e437016f0de49638a002b5058fe63f00ab05c2c03100e706b02511d40a96dc3802b50bc2ec38a002b504b3803f02b50590843100e7c2e426048306b0bc3702b50a96e438a004830488be3f00e7b39e2202b50590a835081605c22708f806b0c239a10c7fbada2f00ab0488dc31048204b3c23500e70590270b9905c2f439a001ce02b9c63f0d5abaf8220d5989802600e7b3ca2801ce0590b638a0039b01ed823f00e702b9e63101ce03bb9c350d518986280e30b3d229a10c6fc2b42f09c901eda0310aaa02ba8a3500e703bba43701cd04898e38a0063d018dc83f00e6c2d222039401edc435047602ba9237008803bbaa38a004747ece2f01cb018de6310e1501c2f6350a9d01edcc37047102ba9838a000e564a02f00087eea2100100001e48a1300e4c2fe2800e4ed19a1054f44d82f018b64be2100197f8e25054f018e923700e3c386299f046b013c843f000844f621054d64e42503897f9627046b018e9a389f01c40126ee3f0008013ca23000e2459a2500e264ec2700877f9e28a0054c17e42f0390278c2108ca3cc625046a45a227054b64f228a000e210bc2f0020188221001b27b02508bf3cce27008645a828a002a60dc02f002010d82100e218a62501c427b827024a3cd428a000e208de2f01880ddc21001810fc2507bf0118ae3600e227c028a0038503fc2f00e208fc00000251002e0e8200014206dd118425038318b6284900e20f0d053e0f2400e202f02f00e1049a21038109a025045f0e8a270087118c28a000e15e1f000803902100e004be2500eea81800e00e9028a001c0011f00077e1100e003b42500e004c62701bf09ae284800e0020a2f00050004230500b30419012c02181b00e01f1f00071e11000f00002d01a221002400035a03ba0033027f0104ce367300df0f1800010200413f00e6020325421500ecaa180360c2194700de02182f00dc02152200dc0500db04020c3402d6531b1600010200493f00152311004d000037241102124a17015501b0020056581700d502062f1700d32c0d2f000a1c101100ce494a000000476f100001021f001d2b11000e01013b0600c42c12007a500228000738111100bf0a1f000a06101100ba2a18153f000c1a0202174400880a14012d0035363b0025331206000102312f0016090025009c0816006e3202363800161415070092101f000c0e008825062e002715021a3500010300751d1e2900151b10004f0d1a00290212000a0213000c1002123500010000080c130058121a000a04020235004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 217 0x502180d02503607a10f00f7dbc4f03e01eeee81221c8e02f7c2b24603dc038b8b8447046a03d5d29c48a900f7891f01000006a500010401119000020dca1500f7f7c2ba3800f7038b8b8c48ac00f7faf9fc3f000a02a0ac31069a00020db41500f7ee81d23800f7f7c2c239ac00f7f3f7c03f00f7fafa9a32001100020d94140048030107bc1300f7ee81da394c00f7081f3702d90f00f78b1e01009c1000b401f3f7de4100f7fafac03602d40301079c1302d402dbc5c4484c00f7051f1902ce571f1800010f003f891000faba1001dde6abba3200f1f3f8823602c9fafac838008e02a0ada40209b0948a981900ed121f1900ec2d1f4702c4ccedee3f0a0f0000f9da1000ece6abde36114501f3f88a4702c4faface399f07560f00f5b600023000f98e12092201d382fe45066b0300fce413075201f3f89248a101d8aad6d23f000abb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e24f00ecaad6f03200ecbb97fa3600eccceeba3801d7d3838c399f02c10f00f4b01000eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c23f00f483fdce32065a0400f9a61000fa9e1a00eabb988839a0065773a7b83f04927fd3e23102cb0300f8f411026e0300f9ae13065501aad7a448a000e96bcbd63f002473a7d631001e7fd48635000701047683fdfc3300e89ba5b439a0039d67f0e63f00096bcbf231010273a7fa3502b67fd48e37033d0183fe8248a000e760e0823f000967f1843100100001eb981300e773a8823700e77fd49638a000e74dc5ea3f019160e021001a67f1a8360ca26bcca03700e773a88a38a007383dad2f00e70000f38810056a60e0c635065167f1b03707386bcca838a002b53af68c3f00093dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f23f00093af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488a83f000936a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feac3f00093488c63100e736a4b63501ce3af6d83700883dad28a100e72894d83f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b523859e3f01ce2894f83100e729fef03502b53488f43702b536a4c438a002b51eb6c63f00092385be3100e728959c35048329fef837016f3488fa38a004831bcec600025f00f3b6e62002b52385e2350026021200f6a212048329ff8038a001ce17e2883f00091bcee43102b501001eb74300e72385ea3801ce2895aa38a001ce14aaf83f00f017e2a83102c50300f58a1000e71eb7923700882385f0384f00e702152f00e70500e6040224008e02102400e713a3dc3f001914ab9600000261003117e2cc3201820300f692120001001eb7374900e7180d2f000a1c1520000c1a0202174400ae0a14006000181b00e70eccec3f002313a3f83100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c601025f00f38811001a13a49c3500420300f6c21200e717e2dc384700e702020a3f00050000ba021400ba04190001000102004618000102000bc29a5f00080de3e431004b0ecdae35002000000a13a4a433003800002e0114abca02005673000738110016141500010000080c00000143000100020002060a64000a0610000c02042e0001021a002c49++unpackRounds 32 333 0xc0502160b0202020208a00906cb0f009f0691ddeb40001800009f07f4eccc01aaa2858000240000b704009f0bdafdbc05caaec509baa3a40dfdcde701f00093d00fb5cdf5530093001e009f06082f00c302086f05020431020b6b083e87899f0cd8b79f9f00bda401a183430024a81000c91d92f8de01dafee38800a510cce4954400a515fca7a944006913df9aa2400500b11e1f00b44e130c0502160b7e001112020b0c09020805800abe010281080202024e00bd0983d1bd4000180000bd03caf8ec01a4f4a88000240000d50400bd08a1af9a01aaa2870c89b9d214a1c9f701f000b1841793bdc95300b115caadd240009d0000c9058888d2400500c9121f0200cc10020636160c6f01c1181102124402b80203bb0402c30e09e90441dbef815000d900001811ffb4a24000d80001e095acdf35002416ebb0c24000d700002412d093861ae8a3ab8000200000cfc0c6fd3100ac0000da089890a74000d604c3aac34000da03ac94a507b592868000e9011e00ea011400ee0902e20602063619066703ee0c092800010003fa3b1700010705f1479193f90bb0daf18e0104ac05a8e9fb5200ed00011421fddbcc47011c0000ed19eecfaf480118188d91b04b00edd5a6bc3100f1019ccd934400c602b2c03401d108aee682589ecebe800300ed0f00ee1a160100ed041f00ee1a02133d00130e13123106030202400c01f40f00f4118db9f001f4f2fc03a6ddadc300270ae7b3c179d3fb1d91dfca0593a99c00f0002fdc14fd9cb81db7c6c593010bab79d3fb1faaeea801a4f4a601adf9a203a1c9fb09edb6e309f700dc04f1b2f54000e003c9d6c979d3fb10e3d99ab40e00f80f0a00fb341e2f04541202000d020c0702060304be090103041f0431040108e78b900142011819c385b24602709017ddbb9422c4eed597002b09fedb8743002b13d6ece407ebcdda06bba1b20ef5cbbf01f000e8079ebca94400eca9f5a53400f00000f702fa9ae44000c504d78bf2400301060f0107011707010b041f0110022a213204641802023e045802020a330110031001190404063f011a000262b010011a1691b0e441014c01e9cd8f0250012805010182adae30015908002a0007012b0cb98ff44f012b08d0dcbc05d6c1d779d3fb06cf80c404da8dc7068bd19a08f0100120011f0f01250f002306041e264218012a0f12035c0f012c0cb693ea47031613b0a29041014402110275040144d0130144a5140144f115014405c1f5ea4100220da3a6c479d3fb0cf8f5ea06d5a2e103a9b8a301e6cae007989a8c4999c70ff0012603a6ddaf0a98d78e0590f1e907e7b8a801f012011a0f13011b0f01071a2b290b0413021f29011c8b1f0125a6000230012f880000024201319f130131f2130131c3140131af150116e78bd8000892ada60892ada300000b80bff40b80bff30002e8afcc01d1d2d10793c8bc06c0d8a70c9cadb81cf1670200081f000100181e02020bad93ee4f011800011bc40000020383d1940383d1930001e00117ac111172d3b79e04d3b79d720112c6fa000685dbc20685dbc1000005ede3b205ede3b1000077ee9677ee95000de78be213f24900f20f1002e00f2100f3041f00f4dfa92202e20101018e1000f4e2ece8360197030104b41302e20daac782481c00f50f1900f62c1f4b02e50f0100ca10000a0adfa93102e501020db21408af0be2ecf04701860cb694ba48ab0d8209cd8af64f00f70ac68b310f7001020d0402e5040107b81303dc0be2ecf848aa01ee0f0100000a9d010104001083011401068e1000f7dfaa280d820bad94c049aa03dc0f01009c1000f709b5f2f04101ee010106b813019a0301079613008f0adfaaa248aa01ee0f0100aa10000a000104bc1009a6010106030a9d09cd8bc04801ee0ac68c9c48aa04d30f0100ae0002300104ca1202e500020de01408af0301079a1304d309cd8bc848ac01eefff18400025f020acc1205ca0401060005ca040107e81301ee09b5f3a248ab01ee06c9f08a4f00f7fff1a43203dc030106f21100f7f3d32805ca08c6eaee49aa03dc0f0100ac1000f7c9f0a83201eefff1c83602e507cbf1fa4703dc07f3d3fc48aa01ee0105f5aaec5f00f7000104cc10020dcc1800f7fff1d038018507cbf28048aa08af0f0100aa00023001048a1202e500020df01407b8030107d21304d306fff1d848ab01ee0589effe00026f020ac81200f701120106ae1100f7030107f813008f06c9f0da48ac01eedfc0e23f00f70001049e1003dc040106ee1000f7f5abb63801ee06a7a0fe48a904d3891f0100d01000f7dfc1823203dc010106c213019a030107f613008f05f5abbc48aa01ee0f0100921000f7c4b7f03200f7dfc1a63600f70589f0ca4701ee05c5e2fc48a903dc8b1f0100a40002300104b2120011011001069413002c02120107ac1303dc0589f0d248a900f7891f0100ca00020001500104c21001ff01130106d61001079c1a00f7dfc1b4395500f702152f00f70500f6040224009c02102800f70f0100ba10000a03d5d1ea0000020100910106e613019a030107de1300010004c4b8a2574c00f70502180d4f000a1c1520000c1a0202174400bd0a14006900181e00f78b0002f7c1f001028f0104d81200010101068e1300f7f8d0ee38009800003304b79fe4444c00f70802020a4f00050000c9021400c90419000100010200461900010f003f890002ee818660000a02f7c28c41001c038b8afc45002600000b03d5d29443003d0000330103f8d0f60209b0948a0056c3000738110016141500010000080c0000014300010002001202060a74000a0610000c02042e0001021a002d49++unpackRounds 32 137 0x4000002020204bb8a8d09ae90c6e0001e000402024e002161cee2c80001a82c02018203c800780006b9e483541600290baceabc01bec0d68f007b0e002909bceddf16a898f28b06007b02eda5d103ccbeb18f060029041f002907fd8cec0df6c4ed87020029021f002907c6b2aa1ae1f0808b00290d04e70eb6f0ef0dbfeaab8412002903f2f7a70395fbdd8f0e00520af0d7bd03e7e4b88f020029021f002908958e9625be9e888b0a00280f9e819b59fea57f0300520f002912818ac702898b8687020029021f00bb020054048afbc82eadaac48500290400013d031701002ba7fdbf33e0a3cc75002e01a81a12020182040695002e0000ae01003004003834a085b81387c2700035060036146e050e030202700039061883e3f31482fb8993003a03f8c2b44800420600446e060833008c00008d03004607001000004601fae6ed01cfde9980003e0ad5d98040070046081f00e50400485896d134001035c882f8058db8b105d7a8da09a1ede101f0004d5419004e1213004f080a0530031402004f0e001434b6b49e09a1eddf05a6848804dc93df01f000470eea8eb04006004f0a1f00f500009f04004f0b8bd38b450014379d94fa0c88cebb0191ced8029f82ac01d5928305f013004f0f02fd022baec8ab0eafda8194001429c5d1ca400055018584c944003d11d0ef8c4000550600561014005709110100ae30f1dc9108ecc69b8f00182addc2dc0197f19180005706c898af44003f179482f2400b0104081f01005707a5dfe74f001800005705f2898801d5928104b5d5ce088efee301cef4f205f00f0056021f028a32b8c2c50af181d98c001723d3c8c27d9fdf7000570bdaa0d5440098dae9a6310800570608020400000001029f005836adf5dd06fbcec18700181e97aef604bef9ec8000590fcfd3ed440059d09cbe31005d541b005e680a0c05020a0200000304b500600800ce05ca839b41001800006109e5f8aa01cef4f40880f7c011819f93059a96e41cd6c1c601aba69e0df000650c006618500b0c05020e070a000506c6006a041a006d04001818f0b0b840006d9a96e60ca183fe15a1abd1b100651aeafad202b4c5c905cbb2dcc00079361b007c1008500c0c0502120997000a061000810b008000008309ea8fd941001800008301fac930012ec309baa3a250009723eba2a401e49dd884007f00008b0000830001008b011f008d0a0629008f0f10008f06009104022c010837dfc1830cb9a6878200abf5e204f4d8f16200930000b722c6adfe48009707d685cb4400970395e8fc40005f06f5d4e440009b011d009d081a00984e11060802020872000e01000100140001023ceff2ff07a8f48b9e00181d92f8c001cda4b001aaa285c000240fb5cdf540002423d4f6800481e9fa05caaec509baa3a40ce6b7c701aaa2870c89b9d00aa59bf901a4f4a60db7d286589ecebe09b0948a005623f0000738000001410001001e1a1202060a70000606022000030204024e1350++unpackRounds 4 4 0x20406b1c78e61cee3f001b0010400040204f386b806f0001c01a82e01820264001e02e1aac00291dbf882001d04000002020231988905a49ec201bec0d661cee2c80001a82c020182030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q0:List Round:=FullCountInput.inputs.zip (unpackRounds 32 315 0x1602021702501500f90f1804c0061213a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5d008b2d413a4b08002f60ecdc2380f00e531e5dc3f1804bb0605e02d4f1b03c857582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380c00e3010027cef65f1804ba05be2f2107900f00f20e00980a0de4954e08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080b00e30f02a9219eb01642170b4d05a42f1c02d60f05aa070b0098100bc2e94f00450a96db3804bc050036b31100f2c2c102000021ccbe0bc2eeb900bc080e00e30100001bdbba6f1800f205902f1b04ba0f05ab55180a0098100a96e34f1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470a00e30f0cff16cb80301401200c1f0058f6101a0c230f1600f204021806b0c16f159705c2eb01005800e3a71802dc00003606093a15b6f606b0c660000fc2f8290b00e30100001297ac0a7f1400f20f02d6e4104610a105c2f13f0fc70590b13800f2b3c12913370488db000000138fc205c2f6c80e000590bc380c00e301000e8e9c5f1900f2bc1f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290c00e301000ad2ee5f180fa204a22f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5210a5eb1dc04b3d4500deb048992380800e30f02a90898d2321800f2048a2f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380800e30f02a806aafc32180f8003f02f160f7f0f01e401067f55180a00981403bba94f0eab02ba9138075901edc33803c60100e3d3150a0ba5d403bbae500dd002ba9e380b00e301000004e7f46f180f6b03de2f1404a50f0fe305082000f20a0a00981a02ba974f0ccaedcd2900e3f51a057d018de7380eb2f8c202ba4002cd01edd8390d00e20103d9d80c026f16066d03ca2f4700f0edd32f00f0c2ff2900f0018e8900480f0d7e1702ab05bdca01edd660000fc38a290d00e002dab63f1900eea01f4700eec3852f00ee018e9338057c7f8f28057c64bd01020004b4e801c388b8000f018e9e380900de0f09bcf5c2201800ec03862f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280900dc01000001b0966f1900e9ec1f4605747f9f2f057464eb280574451805820009ed3c1500cd02e5c87fa25003bf64f6280900db01000073be5f1803a302d22f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280700db0f02904bfc2118057202bc2f1a03a20f048d0411057245a72f0a5d3ccd2808fe271808031883290480c1aa45ac4009123cda280a00db010033c44f18057002aa2f1502b90c1f04890000e90a0a008f0a3cd33f097727b92800db0118a3014700cd10db020001018d903cd8a7000e27c4280c00da22b40e024f17056b841f4600e827bf2f00e818af28057c10fd023801180ddb0102005eca27c297000e18ba280a00da010014a24f1900e8ea1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370900da0100000af05f1900e8d01f15055d0e050202045f01d503039b0e008e0a118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370900da01000006a0146f1401fc12020401b65f1e03950f00e455150a008e0e0e8f3f000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370800d9c61f009dda1a201300e70e1f00e7a0101a01cb0f00e70a0a008d1609ad3f01cb04c52800d9b3000239002e7d1602d5a809b230000e04d2280c00d901a6083f13002d06020402018e2c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370900d50100543f1800e2681f1500e20e020502065f00eb00002b55150a00890a03c13f01d3a91900d4411802c204002a05b003c64402aa0001b4370800d301001e104f1300e0040212024e2c147f000d0d00d30600c50a17001200011f57580055460a00870c01af3f00f1491800d2231801a90100202413000efc01b23000c556180600d00f022c0c18201300dd10020402365f00dd0b0600d0081f00434f502700244d100a00840c4f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd08020402242c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 451 0x160202170250000d052008590c032f01d78701883101d785182501470a03d5d29d026f00a4851a0b460500a4b1120db0011600a4a51003af03120e0da3928e3f01f502c9a7340e01c606dba5d001c6f9978f119e86a0d85396f27cd1a403d5d2a0d00010038b8b90483101b6179a8494145f2e01c3061f01c0e847202e00010f0b5683018430083d811822013314038b8b8b5f01baf7c2b93901baee81c93901ba02a8dfbf01a4d18488110d8b0898dcb24f0501baf21f01baf21a016a01c7fcea6f88b37bb1a0038b8b8ee00010f7c2c6392d01a30f01aec2102e01ae06020bdc445f220a5e151f03447f01803800d47d17210a0e02f7c2c14f01a7ee81d13901a7dbc5b3024900ae01edc7370409390f10c208be8f864096d97e1201a40f015744959a02f7c2c4700010ee81de39290191159f89c41a5f2c0001020bca424f21019d120f2f1bae0805020202797a7100cc77171e011b1402ee81d95f0197dbc5bb3908ed020089931501790001c894cb571501970884faea02fa9a9b8f016febd6a602c8ce9b70018ef4049a859c02ec82c792018a01bac59802ee81dc830010dbc5c8391d01790f00de13ab913603030b1e0b2f0bb2403f280001021f018c000001051b01820f16a7dbc5c33005ea06007b9b11008c060171bf110181c1928d390305fb0f0fde0598acf24e01818c110181029fc9f032efac02dbc5c6ba041c02a0ada8481d016e0f015311c4e5c04328017d020b983d4f210470140b2f0c190000777800756a1a01021402a0ada35f09ae070078c71005c3030078810024177701b3c5e947030a0b06017105abd5d46f88b37f017a01c9f6e602a0ada68d10c101fafad44823016c0ff1e2b01a5f00010919192d020b803c4f21044e100202094f05a1757626003873111a01020e01fafacd5f00a8f3f88939016add002b1704018fa5f447045a0909016d02cdf9de4f01865396f23301725cca8219ee8001fafad2a30010f3f8963922016a010ea4f3ee5f12880b1816ae0a0ae23c025f22013b0f04760401716b161901000601f3f88f5f0a520300780416b102100170d382f9014500788d1a01700c02c1c81e0170bd9ef001ae82d427e1fb12beb123888a01ea81a102908d8601f3f8940df50ef20001e6abf2571d01520f01230ce9dbe24122015e04020c04020ac83b8f02b30a1302a60a012f07ae6d6e201d0159180601e6abeb6f017000006a85170333cceead39004d05014ad7120603ff0f015105cddfd45396f101c6ec9a01e6abf000fe0eb501d38390481d0149010bbf84ba0e6f2102a7180aae374f02a70a13029a0a1f0b58070704001600e90801d3838b5f0069b91b014797f92a0c300001aad6f1570c330b0901470589fad25396f228cef001d3838eef0238082201400aa3df82145f20014e14020a98375f1703c502172f014d0a014865151411071001cceebf5f02980600628111028c02006295150bff00003c91d2560167a9a2c603fc9bc17406013b04eebcb22ce0d801cceec4bf0e4801bb988e481d0133099fe0fc4f200001020c0a88365f14013c1c1f02770c013865151200d21a01bb98875f0010aad79d39012ca31b11270bb280380608680f013302a2e9d001bb988c87062901aad7aa480d012c0f012d099fe0371511010f038509fa34381408581a022f013a0a00676846003565161200d11a01aad7a300007f005bad19012bf31b10ec45dcea3804dd08012ef91e012e04c9ceaa01aad7a881061a019ba5b84817012a08a08ce64f0845011b013509e02f1501391a0202154f0001010b9c6768653b1200cf1a019ba5b35f0fc20183fdfb48005c040129851206f969a19c380282f9faae35012dd01b038703c18994019ba5b6840eb20183fe88480b01290f010c07ace4da470832001c013509c6343f1404bf1e01133f002a0601370a1200ce180183fe815f0f8c7fd48d38107d73a7f938107d02e5e58c6f88b301d2f8fbb80a012d028b8fae0183fe868f000f7fd49a380b01200f010306c198b004571500350f102f09ac343653012d7fd4933f012d73a88138012d6bcc9738003c00011e27be24025afc1d012d6490ea7fd4986c000f73a88e3815011e05d9a6f44f1f012d099433024f27012c65662f0128001100c51a73a8874f012d6bcc9f380f1967f1a9380f192ecfae38012d021008012dfa459daa73a88c7f000f6bccac3815011e04f8c69c4f20012dfa332f1e0001021f03790714012c04186bcca55f0dec67f1b1380ee560e0c53808e40041e9ca4702012b0f0248018af1fc1fbbda6bccaaa40af367f1be381401180104aaffe05f1e01260408e0334f1503710f024b0a012161151000b21c67f1b74f025c020050cd0102340050a91808c0005282a4470a03717c8f8c67f1bc6f06bd60e0da3814011703edd1fe4f0ca4001b0123ca1f15012616022f01250a14012f00003261151000c01660e03f0aad000051b3170117cf1a089c00018abaa0570254fa17011a02a6cb8660e0d87c06a1004dc6be4714011703b2db9c4f08840119012208aa2f15024b180202114f000100035b63640061491000c0164dc6b94f01943dadd7380117cf1a024d0203a4a6a4e201a9e3a173013a48878130011aaaf8fc4dc6bc6e067e003dade44714011602fcb6d4185f0d00010f03750890323c140344160d2f002b03042200495f60240234011000bf143daddd4f0194040050d7120189000050b316037f005ba78a47023b00011d018bb2f801a9e39f01a4d1820b9ae23dade203f9065c003af6e447120108010002c8add8067f1405360f004a07f8323516011304012f01125d5e240323050e00b1103af6dd4f000f36a4bd380046e91a002a050102cd0001c5b0ce01c5b0cd00b101073ff3843af6e26504050036a4c8471100ff01029eaed60c6f190753040a07dc305f16031e021f0213081000325d180e00ac1036a4c34f0043f31a00fdef002a051f2894f73701135cca8232010301bcc1a236a4c67202d9080e00fa0f00ad01f699a81452150646041f005d07c22f301605160f01095d5e00005b5b0d00a9103488f9005f042229fef73700360200fa9b1400010001066caa9434010976bcfe3488fe69000f29ff84380a00faf41f00dfd393b4331400310a1f0109a82f231403de0e0b2f050b06010459150d00a91429fefd005f05082895a33704fd020040e114031100003f70f8ec018fafd1740103a960eb9c29ff82008402232895b0371100f401b4dc984f140102041f015d07942f321e02040f00fe59160c00a3142895a94f02042385e93800f2871a002000021bcee700007600ffa752bbb42895ae72041d2385f6380f00f40101998cfe086f130103061f0303fa12150203101f01035b5c24003059150c00a50e2385ef4f011800003e9116003f021bcf894700230400f4a912020532e5cf0074eeb62385f4a304131eb79c380e00f201000181aaa0107f1401010f005c06da2e1441000d0d00f30600e5120209020202067700315b5c59370c00a20e1eb7974f03151bcf913800f1cb1a001e020100003ceae41eb0a932e5d102000066948e1eb79a07f402d9011bcf9e470b00f10f00a76cfed4164114012f040c2f015bc02e163006000d1c0202174f001e08150129011000ff0b0c00a20e1bcf974f003d0214003cd31100110100efb91500210200efa3fb0002005195fa1eb0a9289bd21bcf9c02f3000f17e2e0380b00ec0f009859daa4044113002f0a020402020406a82e9f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea8b00023600f91b99f617e2de60000f14abce380b00ea0f00964b8ce4301900f906942d3f190001021f004e595a00000057640b009d1414abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5d0119bb214abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac412000102040204020605fa2d9f++unpackRounds 32 430 0x4000000025000289eb6a001a4f4a674010028061f00ecb7c7f303a8a393740600270f00c40300272cc2ce07ebcdda70010028041f018a0412002a0a98d78e04a5e4bc84002c44ffd63200300e9c040c400c7806068cadd50280c6e59400353bd9f033003c06003e0e8a05080302067400db03008dc8b0b079d3fb0efcb5d64edcb379d3fb01f400470a004812150049070a0530069b0417004b06000e0d95eaf679d3fb4edcb3a0004802848aa040004e06004f06020e82080a0502089801e30500500197eeab4999c70fc5cf9e03a9b8a301e6cae005c2eb4999c70af51000520f022103019b09d5a4eb02ee92cd8500130b8f8ca040005701dbe78d43004104b3eec8400057060058101700590906083215830301d10e8a99fb01c6e2c28700160ae0988c2ef49470005c90dc9d34005ce8e32101f33fb9f3e04c00630e820a0c05020c0200951dc50102bd0416006a04001705ecaaae40006a4999c703bcef8206cfd4ebb0006308adf7e879e4be700076d41e0079180dea0b0c050212049908b4050a7b0600820285db9044001700008005a2e1f203faee9580008e0b81e58447007f2fa3a73000650004008a0f008d121c00900e0c05021451012606110291041e00923cc4e0099dfefc6baefca8001acfaac93cc4e0650091018d8ada6e9bf570008a0390b1fb3cc4e0039eaeb2b40200940f00950e02d5e81106084309820313b90507590ec992c95bb3c37e0015cef6a26baefc6000bc0aa6b13a009e0696d035007dd299f874b2c504cfa5d8a402009f0f00a00a1e00a1121500a1051124010e7d0106c1081e0255c7da8a310038ecf08603cdb5987000220001a20600aa01bed6c002a4c9f303ee99ae029cf6fd01f0009d0193a1aa74b2c507b1aba30907a23ab0838c4f00bc041600bd0de8133300c014000d3502a202111b1801020e0e04042f00c803001707ecf0864000c7000025038d9ee34300240b8ae8ce35d6c603d5c1993cc4e005ebcbee06fbb89107f000df05f29fc83cc4e01eeee463d8e8da0d00d60f0600da0a02060dd6176f01d6001326001d040602f80f00a6021400e435d8b54dea9d6000e501918bfb4000230003660600e435d6c605acabb1700103029dd0a84dea9d06c5c78c3cc4e0018feca303fe00df6a91953300b7001100f20f0a00f5041f0ca50dd41b0642064c0603043e10d5040b10a910eca097019ce07f08c109c3da9e03f5c6df8001230ce1d2e6058ff2f18907012a84199e8604d5beee8f00fd4282853300d20183af9b4800feb1c3863416010b35d0c1d44f0a01120dd41e3f025502160304010b6e091b0210011b0404083f01207980d6199e8660012143a89e3000250382a6f9430024ffccca3002d30401426cc5c9199e86098eadec74b2c502b9f7a002d7e3b506fe02a700011603a6bce944027bb6c8863400c6fc95b853a7c371de84901c01350f013aae100c013a04060dc4225f02a202180202155e060a001b1101490804023f014903003d8aeba03101480000260492bff343063fffccca31014700002e07b3bfb747002e01fcdec343011b00014700002c03a0ffc405bc9e9980002704b198be059dde87830165bdb6c63a016505bda530011443a8a01dec9563230159011f10015e0f005a0a040db4270c620b069d100202020b5f093007080000401814270e138281c71798a36f88b3bf017201b3f8ff4000250410830201720001bd00077b0b09a30599da8e4b03770b019195d8d86f88b37bf4a09e019501f9e48843032826af8c188ba502cb9cdd0188fffa02c8bdbc53bafa06f727018c318c89b04f0b01960f018d0db42c0c490b034e1602021102021000000daf035b6b161b03650f078814d0b5bd01d9b7c9800a78a3aad430019c000f1ce5b5cd5396f20c988bfea4019c00002c04e5d6e5480cb509019b0005ec0c01be02d3b9b24e01c2a2a9d23101e6ea1501912ce7e56f88b36801770001b804c5a3c0199e8643a8a0a603890001a058c4f41ccf8d92732901ab011f01af1a131a01ae0a0602020d9c330802020abf0645010f0a430e0b02024f130c021101bb0f01440e32e5cf0006cfefcc0486b19fde01de0d9384ec07c69fc78a0501e5841f01e5e099ca300f08ad05e6f1d44f002701a7b0e44001e70803fd04bdba37018a048cdf834100240598aecc47015a0001e20601c11bfda73003d8c2c696382801d70f01d82cd4e9c8451b01e3081f04079a36232404070f0660041800010f016c0e086c0592fcf75cca807002060000078be1f8610606c201ae82d427e1fb7f01f10004760a06c40e0f900301f300047a080d021601b4c9a24f01e604c2c0be02cff5b3840216d91502169803d7dc8e5e01b9668edf4dea9d6006860001ccbbc6cc3039020d011f2c02140402080206020d823f9f021b0021045a1a1f0f670f110468020621330cb80f022ceb11011741f1d0310206fa01dcc8f24f002d06c394ea400e094205c0de9a4f0209fba2da310204b106afe6ce4f0206000235059fd5e64a04b2861a0234861802340a96fb9002cff5b58c01d64096d701f0889e02e99797b3022d0380a19802939ec58301d405a7c9944444022f28dc98d04f32023a0d80460502186f023f1512000c1a14000c0415150b1c0e05020401026f2b04a10f01a30e08bc05c5e2f54000efbf14011ed091af360a092e03f4ab9c4f0048c0e28d3004ca070f024ecd9dc63f04c99d19090b4407eee7d64f02200004c5020f024e06d3f58802e6a9d1199e866d82d2ef022901f2cb886f88b301d2b7de010005c5e301f4420241a01f00ab2586c6b0120206732f0249061f021104020ce84e0d6100161512000c1a131f04881a020401135f049809022204ef01a92538083e060e2f00eac914024ca31805a10002ff87a3560106e205f2d3dc01fea8bf8f024f06db9cb048027ca194aa38024c0704920a8cc3f64e06e4ab18090af207cd8480199e8802818ba203e1a2bf00ff06b504024c029aad844b01ee03b4cff2199e8801929edb0195918000f300090589f0d4414a023d0f02450a11000a061038023f060cdc534f0001043001f00a072f0698030913a5170001062d019a0e1f00eadfc1ab3600ea021500db93100349030246dad6bf320246038187f273a3aa4096d9a402024708f5cefa4f021b000246b1150c0246ae98e23f16024601f5c59e4f021902d783f44001e830abe25396f24096d9199e8601e0979d039d989e05f7016adfc1b83646022821fbbba24f000c02042e2c065d040ccc554f000c04021c352d02250c040103065f00010001a138330188081f0010c4b89b380220d51b00090000bb029c87cf440460b11a046003022007f1b3d802c9a57e04660a07022303f8dff44f002d0004620a04022302898de801a9b7822396a7bf040d0183cd9d018aea8e8305ad04c4b8a8474202171f83f8de4f03010931042b0e0cb2534f20000d1c022f01ee1a0202021518157704270302299b019c35011099122e016e10062f00140400c4dd140210e51b00ed0000b373a99d02a9a2c874044109050214018fdd924f00300004420b0602140399a6e202ebd6a88f043b04b889a474a59f7602021205f081ba1798a30186a0d812ab88ef0378000004b79fea663e020a0f0213013a00010212060c9851167f20000d1c0202174f0027180200001155004604000c95019630020d93152c016f1404b79fe3000001029f00beef1701fa0103d5d28b006700be8ad901c5b0d069022d005195fa400c02010480f4b8049a859e8f022e27e1fb029fc9f0700a01ff07b2a0e003c3e48627e1fb4096d901ffa1ad03ff0601fc0583e68804b79fe88f0010f8d0fa393801ef1c95f7820e5f2e004f041f000d0c984e362e0001020a000702060003029f0056018d018e40006d8b1529015e1003f8d0f55f00dc0000b397170010011400b38afb023100a3011500b38d5195fc018bb2f801a9e3a101a4d18201f0002400002ea9a2c603fc9bc1018fafd10001c5b0ce01c5b0cd0590d5f8029fc9f201f9faae02c9a74096d917f0002902c8ce9b470028049a859c02ec82c706a08db201a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401ea81a15396f202d4f4f403f8d0f800000024f3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c65600010019bab1bc14632c000102062f0001020c824b43++unpackRounds 32 13 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f00eca010200020205a1cbce018ffbc009f800180a001a02c1c6e642001d44ffd6de1a0eb002029000200410002102fbc2b44300250100260e9e030442002739fbcd01aaa2877709002803f080a8038991fb8f050028060000000202020201a0b1d30287a08001a4f4a604a5e4bc1ccf8d92010044ffd6e01a12020e9c0419ff++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f00eca01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q0 : Segment.Describes 6 13 1330644130 1417710524 10 (result 6 13 plan6q0).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q0 : Segment.Describes 71 13 1330644130 1417710524 10 (result 71 13 plan71q0).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value0 : ones 6697415 (unionWord (result 6 13 plan6q0).2 (result 71 13 plan71q0).2)=6626818 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual0 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+0))+87))).card=6626818 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=0) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q0 good71q0 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value0
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q1:List Round:=FullCountInput.inputs.zip (unpackRounds 32 196 0x2180d0202504100e70a96923f00f3b8002316430de4883400e70ecdb637008713a4ac38a000e706af2f11e30a96b232001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f000906b0903100e70a96d63502b50bc2e437016f0de49638a002b5058fe63f01ce05c2c03100e706b02511d40a96dc3802b50bc2ec38a002b504b3803f00090590843100e7c2e426048306b0bc3702b50a96e438a004830488be3f00f004b39e3102b50590a835081605c22708f806b0c239a10c7fbada2f00aa0488dc31048204b3c23500e70590270b9905c2f439a001ce02b9c63f00e703baf8310d5989802600e7b3ca2801ce0590b638a0039b01ed2f056302b9e63201ce03bb9c350d518986280e30b3d229a10c6fc2b42f00f001ed21055e02ba8a3600e703bba43701cd04898e38a00479018dc83f00e6c2d222039401edc435047602ba9237008803bbaa38a004747ece2f0009018de6310e1801c2f6350a9d01edcc37047102ba9838a000e564a22f00e57eea2101d700018e884400e4c2fe2800e4ed19a1054f44d82f038b64c021046d7f8e25054f018e923700e3c38629a0046b3c822f000844f621054d64e42503897f9627046b018e9a38a001c426ec2f00083ca02100e2459a2500e264ec2700877f9e28a0054c17e42f0388278c21046a3cc625046a45a227054b64f228a000e210bc2f0016188221001b27b02508c23cce27008645a828a002a60dc02f00e210da2100e218a62501c427b827024a3cd428a000e208de2f07070dde21087610fc2507c40118ae3600e227c028a0038503fc2f000808fc21000e0000080e8200014106e2118425038318b6284900e20f0d053f0f2400e202f02f02a2049a21038109a025045f0e8a270087118c28a000e15e1f000803902100e004be2500eea81800e00e90289f01c0021f04f8017e2100e003b42500e004c62701bf09ae284800e0020a2f000a0900b30419012c02181a00e0021f00000201007f03f20210000801a22100d20003ba004602830104ce367300df0f1800010200413f0007011100df421500ecaa180365c2194700de02182f00dd02152300dd02172500b10c1302db56532a1600010200493f0014231101ae0100243302174a17008801b0020156581700d902062f1700d82c140d3f000a1a101300d2494a0000475f100001024f2f001c2b11000d01013d0600c62c12007c50025438000738111100c0080a2f000a06101100ba2b1602154f000b1c0202174300940a14012d000035364b0025331106000102312f0083090025009c0816006e32023638000d00142400920c00ea041e000906008825062e006c17021a3500010300751d1e2900151b10004e0d1a00290212000a0213000c1002123500010000080c130058121a00090414000100004c1b0429001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 210 0x502180d02503607a10f00f7dbc4f23e01eeee81a63202e5f7c2b23603dc038b8b8447046a03d5d29c48ab00f702a0ac3f011c0001048e1100f7ee81c83600f7f7c2ba3800f7038b8b8c48ac00f7faf9fe3f00f702a0acf0410c1602dbc5b24500f7ee81d23800f7f7c2c239ac00f7f3f7c03f00f7fafa9c320a3700020d94140048030107bc1300f7ee81da394c00f7081f3702d90f00f78d0201e6ab9c6e085801f3f7de4100f7fafac03602d40301079c1302d402dbc5c4484c00f7051f1902ce571f1800010f003f8b0201d382ba6000f1e6abba3200f1f3f8823602c9fafac838008e02a0ada40209b0948c981900ed121f1900ec2d1f4702c4ccedee3f00ecd382da3200ece6abde36114501f3f88a4702c4faface39a0075601bb97b64f000a0000f98e10092201d382fe45066b0300fce413075201f3f89248a101d8aad6d23f00ecbb97d43200eccceeb23600ecd383863801d8e6abec39a001d8019ba4e24f00ecaad6f03200ecbb97fa3600eccceeba3801d7d3838c39a002c10183fd3f06810001f1801100ebaad7963601d5bb98823802becceec039a000eb7fd32f11510001efce1100ea9ba5a63600fa9e1a00eabb988839a0065773a7b83f04897fd3e23102ca0400f8f410026e0300f9ae13065501aad7a448a000e96bcbd63f001873a7d631001e7fd486350034021200f8fdfc2200e89ba5b439a0039d67f0e83f00e86bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f00e767f1843101dd006bcc964400e773a8823700e77fd49638a000e74dc5ea3f0ad460e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e70000f38810056a60e0c635065167f1b03707386bcca838a002b53af68c3f00093dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f23f00093af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488a83f000936a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feac3f00093488c63100e736a4b63501ce3af6d83700883dad28a100e72894d83f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b523859e3f00092894f83100e729fef03502b53488f43702b536a4c438a002b51eb62f00e72385be3200e728959c35048329fef837016f3488fa38a004831bcec63f00091eb6e63102b52385e2350027021200f6a212048329ff8038a001ce17e2883f00091bcee43100e71eb72500e72385ea3801ce2895aa38a001ce14aaf83f00f017e2a83102c4001bcf8a4400e71eb7923700882385f0385000e702152f00e702172500ba03008e02102400e713a3dc3f00e714ab96310051011000f5cc1201820300f692120001001eb7374900e7180d2f000a1a021530000b1c0202174300ba0a14006000181b00e70eccec3f00e713a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c6014f00090ecd8a0140001913a49c3400420300f6c21200e717e2dc384700e702020a3f000a0900ba041900010001020046190001020bc29a4f00080de3e431004b0ecdae35002100000a13a4a433003800002e0114abca0201567300073811000d00142400010000080c00000143000100020002060a64000a0610000b04000904160001021a002c4a++unpackRounds 32 317 0xc0502160b0202020208a00906c80f009f0691dded40018800009f07f4eccc400024d210cce443009301009f0bdafdbc05caaec509baa3a20dfdcde501f000930fb5cd340138011e009f0f02240810001c011673020420020b79083e87899f0cd8b7a19f00a516ebb0a401a183958000a50400c91d92f8de01dafee38400a510cce4934400a515fca734015613df9aa2410500b11e1f00b450130c0502166e018f100401020b020a070206a10102800f0081041000bd0983d1bf4001090000bd03caf8ec400024861ae8a3ab5300240000bd08a1af9a01aaa2870c89b9d014a1c9f501f000b11793bdc944008d15caadd001a4f4a88000c5058888d2400600c8011f0100cb10020638160c6f01c0160211140f026402b60003b90e027c03018641dbef814200d80000e711ffb4a24000d70001df95acdf35002416ebb0c24000d600002012d093841ae8a3a98000ceb819c0c6fd5300d20ff5818801a4f4a604c3aac507ebcddc03ac94a506f78d923e84f40cf00100e90f00ea011300ee041c0229060206043419067203ec0e0b02024805263b1900010705f6479193f90bb0daf379d3f91d91dfac05a8e9fb04fe00ed04011421fddbcc4300460000ed19eecfaf4800c600011419b285d601d5a6bc8700c6019ccd954400f102b2c0a979d3fb7400d20000f1589ecebe400300ed0f00ee1a1600ed04042e00ee180202134e00121012043d050204300e01f3081f00f4118db9f001f4f2fc810027900ae7b3c179d3fb1d91dfcac3004a00002b14fd9cba1db7c6c5840107fb20cfe2ce01adf9a203a1c9fb09edb6e307ebcdda04f1b2f70afa01030000b503c9d6c979d3fb0593a99c0bd0affe00f00e00f70f0a00fa341e2f04591600010b0e090208050603be033b000a02220402083f0107e78b900143011719c385b246026e17ddbb9622c4eed588011209fedb874300271bc2babe06bba1b20ef5cbbfc00243079ebcab79d3f97400eba9f5a53100ef0000b715f482fe03a6ddad2cc2cc04aac9a600f00301050f0106011706010a041f010f02121a2142046f0a046503035003035c000a01140f021304062801190daac6b04201191691b0e441014a000892ada854012600000fdbcffe62015c79d3fb3808012e0fd38aec08d0dcba05d6c1d579d3fb06cf80c404da8dc74edcb306daadce0fff100124011f0e01290f00100604061a26520b012e02002f1b024f041f05520cb693ea4815b913b0a290410147b4150147000148d0130148001401480215014805c1f5ea40014c939fd80cf8f5ea06d5a2e303a9b8a101e6cae007989a8c4999c70bf5012903a6ddaf0a98d78e0590f1e905d6c1d70dbdfa8005f012011d0f12011e0f001b1a2b2a1804200f190121041f04220be2eca641012100013488100135a0120135000136f21301360014013605011be78bd80892ada60892ada502000b80bff40b80bff30002e8afcc01d1d2d10793c8bc06c0d8a701e9cd8f0e85fac81ff21c01110f1901122c1f4c020a0bad93ee4f0113e2ecc432127783d1960383d1937000440cb694ac401084d3b79e04d3b79f02810117c6fa0685dbc20685dbc3020005ede3b205ede3b1000077ee9677ee9500000de78be013f2ab02e50adfa93f02e50101048e1000f7e2ece836019a030107b41302e50daac78048ab02e50ac68b3f0f700adfa93202e5020106b21308af0be2ecf04701860cb694ba48ab0d8209cd8af64f000a0ac68b310f700201060302e5040107b81303dc0be2ecf848ab01ee09b5f23f0a9d010104941003dc0401068e1000f7dfaa280d820bad94c049ab03dc08c6ea9c4f000a09b5f2310a9d01110106b813019a0301079613008f0adfaaa248ab01ee07f3d33f05ca010104bc1009a6020106020a9d09cd8bc04801ee0ac68c9c48ab04d307cbf1ae4f000a000104ca1002e5010106e01308af0301079a1304d309cd8bc848ac01eefff1843f000a00020acc1000f7f3d32605ca040107e81301ee09b5f3a248ab01ee06c9f0884f00f7fff1a43203dc040106f21000f7f3d32805ca08c6eaee49ab03dc06a7a0ac4f00f7c9f0a83201eefff1c83602e507cbf1fa4703dc07f3d3fc48ac01eef5aaea3f00f7000104cc10020dcc1800f7fff1d038018507cbf280489a04d30f00f7c5e2aa3e01eef5ab8a3202e5010106f01307b8030107d21304d306fff1d848ab01ee0589effe4f000a00020ac81000f7f5abae3600f7030107f813008f06c9f0da48ac01eedfc0e23f00f70001049e1003dc040106ee1000f7f5abb63801ee06a7a0fe489a04d30f00f7c4b7d03e01eedfc1823203dc010106c213019a030107f613008f05f5abbc48ab01ee04b79f924f000a04c4b7f04100f7dfc1a63600f70589f0ca4701ee05c5e2fc48ab03dc03f8d0a44f00f7000104b2100010011101069412002d02120107ac1303dc0589f0d248a900f78b0203d5d1ca6f00f7f8d0c23201fe01130106d61001079c1a00f7dfc1b4395600f702152f00f702172500c903009c02102900f7038b8aba4f000a03d5d1ea41005801100106e613019a030107de1300010004c4b8a2574c00f70502180d4f000a1a021530000b1c0202174300c90a14006900182100f7f7c1f03f00f7000104d81000010101068e1300f7f8d0ee38009800003304b79fe4444c00f70802020a4f000a0900c90419000100010200461900010f003f8d0202ee81880170000a02f7c28e0150001b038b8afc44002700000b03d5d29443003d0000330103f8d0f60209b0948c0156c300073811000d00142400010000080c0000014300010002001202060a74000a0610000b04000904160001021a002d4a++unpackRounds 32 133 0x4000002020204bb8a8f09ae90c8e0001e000402024e002161cee2ca0101a82c02018403c800780006b9e485541600290baceabe01bec0d68f007b0e002909bceddd16a898f28b06007b02eda5d103ccbeb38f060029041f002907fd8cea0df6c4eb87020029021f002907c6b2ac1ae1f0808b00290d04e70eb6f0ef0dbfeaad8412002903f2f7a90395fbdb8f0e00520af0d7bf03e7e4ba8f020029021f002908958e9825be9e888b0a00280f9e819d59fea37f0300520f002912818ac902898b8887020029021f00bb020054048afbca2eadaac48500290400013d031701002ba7fdbd33e0a3cc75002e01a81a12020184040695002e0000ae01003004003834a085b81387c2700035541500361470050e030202700039061883e3f31482fb8b93003a03f8c2b448004207004470060832008c00008d03004607004e00004601fae6eb01cfde99058db8b10ad5d98001f0070046081f00e50400485896d309a1eddf35c882f6058db8af05d7a8da04f4004100004d0a004e1213004f080a0530031402004f0e005b34b6b49e09a1ede105a6848a04dc93df0191ced80eea8eb009f006004f0a1f00f500009f04004f0b8bd38d01d59281379d94fa0c88cebd0191ceda029f82ac09f500430013004f0f02fd022baec8ab0eafda8394005129c5d1ca400055018584c944005511d0ef8c4000550600561014005709110100ae30f1dc9108ecc69d8f00572addc2dc0197f19180005706c898af440057179482f2400b0104081f01005707a5dfe901cef4f48f005705f2898801d5928304b5d5d0088efee301f0004a000f0056021f028a32b8c2c50af181db8c005623d3c8c27d9fdf7000570bdaa0d544005718dae9a640080057060802044f02a90210005836adf5dd06fbcec38700591e97aef604bef9ec8000590fcfd3ed440059d09cbe31005d541b005e6a0a0c05020a0200000304b500600800ce05ca839d059a96e681006109e5f8aa01cef4f20880f7c211819f9301f000551cd6c1c601aba69e8000650c006618520b0c05020e070a000506c6006a041a006d04007d18f0b0b840006d9a96e40ca1848015a1abd1b100fc1aeafad202b4c5c905cbb2dcc00079361b007c1008520c0c0502120997000a061000810b008000008309ea8fdb01aaa28581008301fac930012ea407d685cb54001423eba2a401e49dd880007f00008b0000630001008b0f008d0a062a008f0f10008f06009104022c010837dfc1830cb9a68982009323d4f5e204f4d8f18000930400b722c6adfe44009707d685c94400730395e8fc40007706f5d4e440009b011e009d081900985011060802020872000e01000100140001023ceff2ff07a8f48d01a4f4a81d92f8c001cda4b006fe0024d20fb5cdf553002423d4f6800481e9fa05caaec509baa3a20ce6b7c501aaa2870c89b9d00aa59bf901a4f4a60db7d286589ecebe09b0948c015623f000073800000001000000001e1a1202060a00f100060602200003020402501350++unpackRounds 4 4 0x20406b1c78e61cee3f001b2010400040204f386b806f0001cc801a82e01840273001e02e1aabe0291dbfa82001d04000002020231988b05a49ec401bec0d661cee2ca0101a82c020184030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q1:List Round:=FullCountInput.inputs.zip (unpackRounds 32 323 0x1602021702501500f90f1804c0061413a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5d008b2d413a4b08002f60ecdc2380f00e531e5dc3f1804bb0605e22d4f1b03c857582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b11a18cc8adc0ecdc05018e30de49a380c00e3010027cef65f1804ba05c02f160c3e0f00f20d0b00980c0de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080b00e30f02a9219eb0164213002d101f00f2a6101c02d60f05aa070b0098120bc2e94f00450a96db3804bc050036b31100f2c21902c721ccbe0bc2ee6000bc080f00e301001bdbba5f1800f205922f1b04ba0f05ab55180a0098120a96e34f1727b0bb2900e3e31a03ca030036831316749a8a0a96e85009880006b0c8470a00e30f0cff16cb80301400f30a1f00f2f8101a0b3a0f1600f204021a06b0c16f159c05c2eb01005800e3a71802dc0000369f00020015b6f606b0c6a6000fc2f8290e00e31297ac3f032b00150b2fe61f4610a105c2f13f0fc70590b13800f2b3c12913370488db000102138fc205c2f6c80e000590bc380d00e3010e8e9c4f1900f2be1f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290c00e301000ad2ee5f180fa204a42f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5210a5eb1dc04b3d4500deb048992380800e30f02a90898d2321800f2048c2f460f9104898d3f1253bba32900e3891a02c7ed190b020bebde048990600de003bbb0380800e30f02a806aafc32180f8003f22f1504ae0e050202045f05990500f20c00981603bba94e0eab02ba9138075901edc33803c60100e3d300020009a5d403bbaea50dd002ba9e380b00e30f09e3e7f420180f6b03e02f1504a50c020205085f00f20a0a00980a02ba974f0ccaedcd2900e3f51a057d018de738095df8c402ba4002cd01edd8390d00e20103d9d80c026f16066d03ba2f4700f0edd32f00f0c2ff2900f0018e8900480f127e1702ab05bdca01edd660000fc38a290900e0a21f091fb6111900eea01f4700eec3852f00ee018e9338057c7f8f28057c64bf00020004b4e801c388b8000f018e9e380900de0f045ff5c2201800ec03862f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280700dc0f029201b096311900e9ec1f4605747f9f2f057464eb280574451805820009ed3c1500cd02e5c87fa25003bf64f6280700db0f029173be211803a302d22f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280700db0f02904bfc2118057202be2f1a00e90f048d0411057245a72f0a623ccd2808fe271808031883290480c1aa45ac4009123cda280a00db010033c44f18057002ac2f1502b90c1f04890000e90a0a008f0a3cd33f097c27b92800db0118a3014700cd10d927055d8d903cd840000e27c4280800da901f06fdb40e20150487120202844f4600e827bf2f00e818af28057c10fd023801180ddd0002005eca27c297000e18ba280a00da010014a24f1900e8ea1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370700da0f028d0af0211900e8d01f15055d0f02620101d503039b0e008e0a118d3e056d0e892806af099f28039c04990000002cd211909801ec000e94370700da0f028c06a014311402b60f00e8b6101e03950f00e455150a008e100e8f3f000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370800d9c61f009dda1a201300e70c1f00e7a2101a01cb0f00e70a0a008d1809ad3f01cb04c52800d9b3000239002e7d00000012a809b286000e04d2280c00d901a6083f13002d0402040201902c7f180001021f01cb031200e404cb2f003400043a03bd2402a70100019f005603a51f17035cca04d03002bc0003c8370900d50100543f1800e26a1f1500e20e020502065f00eb00002b55150a00890c03c13f01d3a91900d4411802c504002a05b003c64402ad0001b4370800d301001e104f140001021202502c146f000d0d00d30600c50a1700120000dd57580055460a00870e01af3f00f1491800d2231801ab0100202202000001fc01b28300c556180700d00100000c185f1300dd0e020402385f00dd0b0600d0081f004251522700244f100a0084104f2f01632b18000f04014b0600ca2a02000052540073001938170700c70f014406101300d106020402262c167f000d1c1800c90000260a14003a02013f3738280029351308006e311f008f09002800a70817007732023638000f0000143608009a0c1f00010908008d29062f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 465 0x160202170250000d052008530c1f0b4d018701884101d485182501440c03d5d29d026f00a1851a0b3f0500a1b102220287029cebab4703aa040e0dfb07c2dbfe4f01f54096d9330e01c6078387cc01c6f9978f099f86a0d85396f27cd1a403d5d2a0d00010038b8b90483101b6179a8494145f2e01c3060206020bea477f2e00010f0c92830184300839811822013316038b8b8b5f01baf7c2b93901baee81c93901ba01848ebd48005100110d7b0982a8fa4f0601b99c1f01b9b002c9a701cac6926f88b37bb1a0038b8b8e03fa0010f7c2c6392d01a20f01adc2102c01ad0f0644de44212d016800007f01805f00d37d172209fff7c2c13f01a6ee81d13901a6dbc5b3024900ad48f69d3701a60b0610b409a7dbce4f1201a60f015502c9a746dec202f7c2c4a00010ee81de39290190159f89c44f019e002b019cca422f21015b120f2f1ba00805020202797a7100cb77171e010d1602ee81d95f0196dbc5bb3908e0020088931501780023c3c94715019609aede8c02fa9a9b8f016aebd6a602c8ce9b70018d049a859e02ec82c783018901bac59802ee81dc830010dbc5c83927017813ab913f03010029003f0bb4403f280001021f018b000001051b01810f1573dbc5c33005e306007a9b11008b060170bf1101801cc18b380307410f0fd206c290944e01808c110180029fc9f032efac02dbc5c6ba041b02a0ada8481d016d0f015211c4e5c04328017c020b9a3d4f21046a121f1672777800754d1a01011602a0ada35f09a1070077c71005b8030077810024176b0ef4e73703090b06017106d5b8f66f88b37f02f800017601c9f6e602a0ada68910b801fafad44823016c0ff1e2b01a5f21017c0f00780b823c32210444101f19140a07200958757623003873111a01020e01fafacd5f00a8f3f88939016add002b16f903b8c8ba4704500908016c03e08a9c4f0182ae82d427e1fb5cca829407eb88f6b401fafad2700010f3f8963921016501000ea4f3ee6f127b071a16a7020a020ae23c6f1800010f041e0319016f01016c6b161900fb0601f3f88f5f0a460300730416a60210016bd382f93503370007bdbf47016b0c02b8bf1e016b06eba1c427e1fb12beb123888a01ea81a15396f201bcf69401f3f8940df10eec0001e6abf2571d014d0f011f0ce9dbe24121015904020c0402020ac83b9f2102ab081f08de6d6e211c015418020601e6abeb7f016b0000658517032ccceead0149052f0a98f6370303fd0f014d04fac8e25396f273d5a801e6abf0ee0eb201d38390481c0146a8000bbf84ba0e7f20015618020aae375f02a50a1302980a1f0b59070702001700e601d3838b4f0066b91b0144971a064d000d5159c0f7350c330403df040601450589fad25396f228cef001d3838eef0239082201410aa3df82145f20014f12020a9a375f03c60a1303b9061f03c60815014d020a1001cceebf7f02990600638111028d0200639515028e00062ab68c8035016ba9a2c603fc9bc1700a013f03c9ebb02ce0d801cceec4bf0e4b01bb988e481d0133099fe0fc4f200001020a0a8a365f21013c0f027d0310013c0f021d01bb9887460010aad79d39012ca31b11280bb280380a0bd80f012f02a2e9d001bb988c83062b01aad7aa4818012c099fe0fe085f1f03e109fc343f16097f0f013a0a00676846003565161200d11a01aad7a300007f005bad19012bf31b10ed7fd3e33804de08012ef91a012e03849ddc01aad7a885061d019ba5b8480c012a0f011c08a08ce6470846011b013509e02f17013902152f062a050057676865371200cf1a019ba5b35f0fc30183fdfb48005c040129851206fc40c2853801566f88b334012ecb1c038802b5d69c019ba5b6840eb30183fe88480b01290f010c07ace4da470831001c013509c6343f1404c21a0213024f070a0501370a1200ce180183fe815f0f8d7fd48d38107e73a7f938107e01f6dcd848015100070808012cf9faae1195800183fe86ae000f7fd49a380b01210f010406c198b00402671d081d0209ac344f53012e7fd4933f012e73a88138012e6bcc9738003d00011f06025cfa1d012eb789e67fd4986d000f73a88e3815011f05d9a6f44f1f012e09922f012e03220f1f65662f0129001100c61873a8874f012e6bcc9f380f1967f128025a00011fa317012ed01008012efb029896a673a88c8f000f6bccac3815011f04f8c69c4f20012ef8332f1a00010f0cf205012a61161100c6166bcca54f0deb67f1b1380ee460e0c53806d7000055871605012c82018af1fa01d2f8f901f2b4d66bccaa01ff0af167f1be381401180104aaffe05f1d0126040408de335f14036d161f01260204900013012161151000bf1667f1b74f025a020050cd0102340050a91808be003dadad470603710f011cc4968e67f1bc6006bb60e0da3814011503edd1fe4f0ca2001a012108c42f1501240f0a4d0001220a12012d00003261151000be1660e03f0aab00004fb3170115cf1a0033030115ad1302559f170118619ab860e0d86c06a1004dc6be4714011503b2db9c4f08840119012008aa2f1502491a02113f000100035d636400614a1000be164dc6b94f01923dadd7380115cf1a006400003f03bebf01a4d182488781a402011d1fc6844dc6bc6f0680003dade44714011602fcb6d4185f0c00010f03780890323d14034614020d3f033f0511023a5f60250238011000bf163daddd4f007f040050d7120074000050b3160381005ba78a47023c01011c018bb2f801a9e3a101a4d1840b9ae23dade203f8065e003af6e44713010c0102c8add8066f1301190f081407fa323615043306032f011508110226010325050e00b5103af6dd4f000f36a4bd38004ae91a002e050106cd01c5b0ce01c5b0cd91021d00010901cfa2d63af6e27604030036a4c8471000fd0100029eaed60c7f00010017010707dc303f150520021f0212061100325d180e00aa1036a4c34f0041f31a00fbef002a051d2981821eb0a95cca8297010401bcc1a236a4c67302d9080e00fa0f00ae01f699a814521502140a1f005e07c22f301605160f01095d5e00005b5b0d00a9123488f9005f042229fef73700360200fa9b1400010001066caa9434010976bcfe3488fe69000f29ff84380a00faf41f00dfd393b433140031081f0109aa2f231400d90e0b2f050b06010459150d00a91629fefd005f05082895a33704fd020040e114031100003f70f8ec018fafd174010360eb9c29ff82007502232895b0371100f401b4dc98085f1500010f005e07962f31140204121f0102020620020a030101030c00a3162895a94f02042385e93800f2871a002000021bcee700007600ff52bbb62895ae63041d2385f6381000f401998cfc085f1401060f0303fc121502030e0202090202087f010c00003059150c00a5102385ef4f011800003e9116003f021bcf894700230400f4a912020532e5cf0074eeb62385f4a304131eb79c380e00f201000181aaa0107f0001001500fd06dc2e144f000d0d00f30600e514092700280100315b5c59370c00a20e1eb7974f03151bcf913800f1cb1a001e020100001ebaba32e5d1a400fd14fe941eb79a6202d9011bcf9e470b00f10f00a76cfed416411401fc0c1f005d06c02e164006000d1c0202174f002e06012b011000ff0b0c00a2101bcf974f003d0214003cd31100110100efb91500210200efa3fb0002005195fa1eb0a9289bd21bcf9c02f3000f17e2e0380b00ec0f009859daa4044113002f08020402020406aa2e9f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea8b00023600f91b99f617e2de60000f14abce380b00ea0f00964b8ce4301900f906962d3f190001021f004e595a00000057640b009d1614abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5d0119bb214abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac41400010204020605fc2d7f++unpackRounds 32 431 0x4000000025000289eb6a001a4f4a674010028061f00ecb7c7f303a8a393740600270f00c40300272cc2ce07ebcdda70010028041f018a0412002a0a98d78e04a5e4bc84002c44ffd63200300e9e040c400c8000062b8cadd50280c6e57200353bd9f033003c06003e0e8c05080302067400db03008dc8b0b079d3fb0efcb5d64edcb379d3fb01f400470a004812150049070a0530022a0200f102004b06000e0d95eaf679d3fb4edcb3a0004802848aa040004e06004f06020e84080a057806520700500197eeab4999c70fc5cf9e03a9b8a301e6cae005c2eb4999c70af51000520f022103019b09d5a4eb02ee92cd8500130b8f8ca040005701dbe78d43004104b3eec84000578015005810170059090608024210ec01022001d10e8a99fb01c6e2c28700160ae0988a2ef49670005c90dc9d34005ce8e32101f33fb9f3e04c00630e840a0c05020c0200951de50102bd0416006a04001705ecaaac40006a4999c703bcef8206cfd4ebb0006308adf7e879e46009def0d42e0079180dec0b0c050212040da90606040a830600820285db9044001700008005a2e1f403faee9580008e0b81e58447007f2fa3a73000650004008a0f008d121c00900e0c0502140d61040291041f00923cc4e0099dfefa6baefea8001acfaac93cc4e0650091018d8ada6e9bf570008a0390b1fb3cc4e0039eaeb2b40200940f00950e02d5ea11060843098a0318b60509220ec992c95bb3c37e0015cef6a06baefe6000bc0aa6b1c04a009e0696d034007dd299f874b2c504cfa594055ef0d42e0100a00a1f00a1121500a10e15006e020401311a0c02082e0255c7da8a310038ecf08403cdb59a7000220001a20600aa01bed6c202a4c9f303ee99ae029cf6fd01f0009d0193a1aa74b2c507b1abf4b30800b53ab0838c4f00bc041600bd0dea133300c014000d350bc1001930030101ae02042f00c804001707ecf0844000c7000025038d9ee34300240b8ae8cc35d6c803d5c1993cc4e005ebcbee06fbb89107f000df05f29fc83cc4e01eeee463d8e8da0d00d60f0600da0a02060dd8176f01d71c00011145001f02140b04070d49041f00e435d8b54dea9d6000e501918bf94000230403630200e435d6c805acabb1700024000100029dd0a84dea9d06c5c78c3cc4e0018feca374b2c506fa00dc6a91953000b701b1c386401300f335d0c1d44f0100f60f0ca30dd61b0642065504042e15d3050a0eb20610eca097019ce08f08c209c3da9c03f5c6dd8001240ce1d2e4058ff2ef890a01288603e18ca85f00fe4282853000d60183af9b4800b181949704b2d79e7415010b0135d0c1d65f090112080dce1e4f025602120603020b6e0d810113011b0a1f01207980d6199e8660012143a8a03000250382a6f9199e8673012300016a00002903013e040458199e860899fba602b9f7a002d7e3b500f602aa04011503a6bce94000eb01b6c884199e88188ba50494a0de53a7c371de8405f31c01360f013bae100d013b060dc6224f02a70b0136040610001b10014a080402024f014a030017058aeb9e4001490000260492bff3430641ffccc831014800002a07b3bfb747002a01fcdec343011c06a2da8803a0ffc405bc9e99c0002704b198be059dde878301698a188ba34500180691d39e05bda57002da43a8a01dec95630151039ed7d8401f015d011f1001620f00250a04020db4270c720b06a010020401090c0000090a000708df18144a0e138281c71798a36f88b3bf017601b3f8fd4000252396a76f88b36401760001be0003810b09a004cbeff04b037c0a019695d8d63c019904bae98643019801f9e48840032b26af8c188ba502cb9cdd0188fffa02c8bdbc04e3dc9105b7978c0bf71c018f0f0190318c89b0470601990f01c40db42c0c4e09034f0f0553111105a10f10035c6b171a07850f01380214d0b5bd01d9b7c95396f207a3aad201f0019f000f28e5b5cd5396f20c988bfca4019f00002904e5d6e5480cb301f9b7d04905e70901bf02d3b9b04e019c00002f05a1f1aa4001e60305b92ce7e76f88b168019e0001b807c4eb9843a8a07a038900019f6cc5c901c58abe1ccf8d92b32801a9011f01ad1a141901ac0a1f0f810d9a330802020a70000500130a3b0f1324041b01c60f058b32e5cf0006cfefca0486b19dc401dc0d9384ea07c69fc58a0801dffb1f87e34f0b08a705e6f1d2048cdf818f01e489b1f63101e408018abdbad23401b4048cdf834001e3acabe43c01e30601be1bfda73001bfc2ea02c083ac682801d50f01d72cd4e9c8451a01e1081f04019a3624250401081f0001011901f10f016a0e08650592fcf95cca827002040000078be1f661060b5f01ae82d427e1fb04c3f3bcbf090fd403c3e4844f04453c9886320474080d02130396cab44f024402cff5b56f88b17402139e160213c505eafad45e01b3668edf4dea9d01929edba001c5bbc6cc30390209011f2e0210080206020d843f7f021700210454161f0d7b0f1006b404330cd70f0228ed11023141f1ce310206f901dcc8f24f022e03c8face400a095305c0de984f02313ee0e73304af06afe6cc4d0d6c000b849bd1c63e04b29f1a0231a218023104f081e64c01d40301e9f088a002e9979770022e0380a19802939ec58301d204c2c0be6588d67444022d28dc98d04f3202380d80460502186f023d1513000b02000c0416160b400e01030603046f2d04a40f01a1000005c5e2f7027e00edc102013300ed811606094f03f4ab9a4f04a651b8923304d2070e024e03abeac04f04d1f918090b6506809ae04f04ce0510025104b9c88402e6a9d1199e866d82d2ef022801f2cb88440909d2b7de010005c5e38290410242a01f010d2586c6b0120206732d024a0f00030204a6ea4e0d31000a1a02021540000b1c121f04971a060302135f00140e0b020208500006ac100060a911370863060e02004f00eacb130254a3180001030254b7f122070405f2d3da01fea8bd4096d9bc025702a9e99a490284a9e39f380a0b1504fe99ba4f07038219070306025503ae98e202818ba403e1a2bfce06d302d783f44404489aad843801f400024d048e84d201929ed97980d41c90ace200090589f0d6414a02490f02510a11000a061037024c06120ccc535f000a052f01fc0c0902024f025803020201a701a8700146a5150001052e01a30e0589f0d15f06c204dfc1ab4500ee021500df9310035b0300dd0484b9e1410253038187f273a3a84096d7a0070254c0b8e03f06c6a81907025403a194a801b6bbba8f1702549e9dcc02d783f67f01f630abe25396f24096d9199e8601e09700f70243059cb9cc0589f0d481002f04dfc1b84546023621fbbba21a5f000b0415310237041f000e0ccc5631023f01009c1c132d0233101f0670050620012da301a40001a1663301920804dfc1b35f0010c4b89b38022cd51b010b000655c5eaf1350470c81a047003022d06e3b7b84096d77e04720b07022e03a89cc609ea867f046d0a05022d05b1e6962396a57f04190183cd9d430217038a8bbc04dfc1b68005b304c4b8a8474202211f83f8de185f030b093004300e020cb254146f20000d1c1f000e021a02024701e90a1602a39b019c36007699122d01761006020204c4b8a18f00010300c7dd140214e51b00f00000b601b5f9a803fc9bbf8404400904021704eabbec02c8ce998f043f0b05021506f485bc04cbd67f0240b889a474a59f6405021306c7f1ca0186a0d86f88b30181b3bc04c4b8a604ff0374000004b79fea663d02060f020f0612390001021206020c9852168f20000d1c0202174f000d1a00001145000103020895019632007293152c016a1404b79fe3000001029f00b9ef1701f50103d5d28b5700010001c5da8b01c5b0cb005195fa018bb2f802f70901fd089af9d402ec82c527e1fb029fc9f000ff01da000901fb0aa2edf427e1fb4096d901ffa1adef0901fc04b0cf9604b79fe88f0010f8d0fa392c01ecdc1f01bd1c95f7820e573101f90f01f6984e252e0001020a000702060003029f0056018d018e40006d8b1529015b1203f8d0f55f00d90000b097170010011400b08afb023100a0010002a6ac93018bb2fa01a9e3a101a4d18201f9faae07f5002ba9a2c603fc9bc1018fafd10001c5b0ce01c5b0cd0007b09fe801f9fab002c9a74096d914f0002c02c8ce9b47002b049a859c02ec82c727e1fb06c7efae01a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401ea81a15396f202d4f4f403f8d0f800000027f3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c65600010019bab1bc14632c000102042f0001020c844b43++unpackRounds 32 13 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f00ecc010200020205a1cbce018ffbc009f800180a001a02c1c6e642001d44ffd6de1a0eb202029000200410002102fbc2b44300250100260ea0030442002739fbcd01aaa2877709002803f080a8038991fb8f050028060000000202020201a0b1d30287a08001a4f4a604a5e4bc1ccf8d92010044ffd6e01a12020e9e0419ff++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f00ecc01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q1 : Segment.Describes 6 13 1330644130 1417710524 11 (result 6 13 plan6q1).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q1 : Segment.Describes 71 13 1330644130 1417710524 11 (result 71 13 plan71q1).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value1 : ones 6697415 (unionWord (result 6 13 plan6q1).2 (result 71 13 plan71q1).2)=6655156 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual1 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+1))+87))).card=6655156 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=1) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q1 good71q1 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value1
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q2:List Round:=FullCountInput.inputs.zip (unpackRounds 32 197 0x2180d0202504100e70a96943f00f3b8130d7d0de4883500e70ecdb637008713a4ac38a000e706aff23f02deb213001d0bc2dc350e590de4903700870ecdbc38a0073805c2a43f02de901300e70a96d63502b50bc2e437016f0de49638a002b5058fe83f01ce05c2c03100e706b02511d40a96dc3802b50bc2ec38a0048304b3823f00090590843100e7c2e426048306b0bc3702b50a96e4389f0483010488c04f00f004b39e3102b50590a835081605c22708f806b0c239a10c7fbadc2f00a90488dc31048204b3c23500e70590270b9905c2f439a0039c02b9c83f00e703baf8310d5989802600e7b3ca2801ce0590b638a009cf01ed843f000902b9e63101ce03bb9c350d518986280e30b3d2299f01ce0101c2b64f00f001eda03102c002ba8a3500e703bba43701cd04898e38a00479018dca3f00ef01c2d231039401edc435047602ba9237008803bbaa38a004747ed02f00e6018de631056201c2f6350a9d01edcc37047102ba9838a000e564a42f00ed7eea210ea18e882600e4c2fe2800e4ed19a0054f0044da3f03a064c021046d7f8e25054f018e923700e3c38629a008d23c842f002244f621054d64e42503897f9627046b018e9a38a001c426ee2f00083ca02100e2459a2500e264ec2700877f9e28a0054c17e62f00ed8c1208ca3cc625046a45a227054b64f228a000e210be2f00e2188221001b27b02508c23cce27008645a828a002a60dc22f000810da2100e218a62501c427b827024a3cd428a000e208e02f07070dde21087510fc2507c40118ae3600e227c0289f03850103fe3f000808fc21000d0100070e8220045600118436038318b6284900e20f0d053f0f2400e202f22f02a2049a21038109a025045f0e8a270087118c28a000e1601f0008038e2100e004be2500eea81800e00e90289f01c00f00547c1300e003b42500e004c62701bf09ae284800e0020a2f00010900b30419012c02181b00e01d1f0007011e003000d901a224001f00035f03ba003302840104ce367300df021f1900df411f00070111028c01422400ecaa180365c2194700de02182f00dd02152400dd02172400b10c1302db551a1700010200493f0013231101ad0100243302174a17008801b00200481800d9021f1800d82c140d3f000a18101400d2494a00474f100001024f2f00cd2b11000c01013d0600c62c12007c50025438000738111100c0060a2f000a011100ba2b140202155f000a1e0202174200940a14003602012a35180045331106000102312f0082090025009c0816006e32023638000c14150700920c1f000a061507008825062f006c17021a3500010300751d1e2900151b10004d0d1a00290212000a0213000c1002123500010000080c130058121a00080413000100004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 210 0x502180d02503607a10f00f7dbc4f43e01eeee81a63202e5f7c2b23603dc038b8b8447046a03d5d29c48aa00f70f01000006a50101048e1000f7ee81c83600f7f7c2ba3800f7038b8b8c48ac00f7fafa803f010102a0acf04101fddbc5b23600f7ee81d23800f7f7c2c239ac00f7f3f7c23f00f7fafa22134a00010694150048030107bc1300f7ee81da394c00f7081f3702d90f00f78d1e01009e10086f01f3f7de4100f7fafac03602d40301079c1302d402dbc5c4484c00f7051f1902ce571f1800010f003f8b1001f3bc1002f5ba1400f1f3f8823602c9fafac838008e02a0ada40209b0948c981900ed121f1900ec2d1f4702c4ccedf03f000a01d382da4100ece6abde36114501f3f88a4702c4faface399e07560f00f5b81102f08e14092201d382fe45066b0300fce413075201f3f89248a101d8aad6d43f01d8bb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e64f03ac01aad6f04100ecbb97fa3600eccceeba3801d7d3838c399e02c10f00f4b21100eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f000a0000f7ce1003b3019ba5a64500fa9e1a00eabb988839a0065773a7ba3f00f6d3e2220d8f0400f8f410026e0300f9ae13065501aad7a448a000e96bcbd83f00e973a7d631001e7fd486350028021200f8fdfc2200e89ba5b439a0039d67f0ea3f00096bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a001ce60e0863f00f067f1843101dc6bcc963500e773a8823700e77fd496389f00e7014dc5ec4f0ad460e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e7014dc68841056a60e0c635065167f1b03707386bcca838a002b53af68e3f00093dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f63f00e73af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488ac3f081f36a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00093488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b52385a03f00092894f83100e729fef03502b53488f43702b536a4c438a002b51eb6c83f02debe1300e728959c35048329fef837016f3488fa38a004831bcec83f00091eb6e63102b52385e2350028021200f6a212048329ff8038a001ce17e28a3f00091bcee43103aa1eb72500e72385ea3801ce2895aa38a001ce14aafa004f01e8a81201dc01001bcf8a5300e71eb7923700882385f0385100e702152f00e702172400ba03008e02102400e713a3de000100020014ab96bf0050011100f5cc1101820300f692120001001eb7374900e7180d2f000a1802021540000a1e0202174200ba0a14006000181b00e70eccee3f000913a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c83f00090ecd8a00015100f59c1500420300f6c21200e717e2dc384700e702020a3f00010900ba04190001000102004618000102000bc29c5f00080de3e431004b0ecdae35002900000a13a4a433003800002e0114abca0200547300073811000c141500010000080c00000143000100020002060a64000a061a000804130001021a002c4b++unpackRounds 32 325 0xc0502160b0202020208a00906c80f009f0691dded40001800009f07f4eccc4000b70c009f0bdafdbc05caaec509baa3a20dfdcde501f000930fb5cd340138011e009f0f02240810001c01145c020420020b6c083e87899f0cd8b7a19f00bda601a183955300c9c71700241d92f8de01dafee38000a510cce49344008115fca734008113df9aa2410500b11e1f00b452130c0502160b7e0189040121036f02062100ba03055c0d00bd0983d1bf4100180000bd03caf8ec4000d50c00bd08a1af9a01aaa2870c89b9d014a1c9f501f000b11793bdc944008d15caadd040009d0000c5058888d2400700c8011f00cb021002063a160c7e01c0140202021102100b8403b80400d90a00d204040441dbef817400d800001811ffb4a44000d70001df95acdd35002416ebb0c240011812d093841ae8a3a98400cec0c6fd3500ab0ff581884000f804c3aac54000b203ac94a306f78d923e84f4b000e90c00ea011800ee041b00ef060206043619067203ec100d2803ec0103f83b1600010705ec479193f90bb0daf38e0104ae05a8e9fb520114a9170114cc1200420000ed19eecfad4800c60401101b87ac924300ca019ccd954400f102b2c0a979d3fb7400d20000f1589ecebe440300ed0f00ee1a1600ed081e00ee0216020202136e001112000102050204710f01f3081f01fb118db9f201f4f2fc8100270ae7b3bf79d3fb1d91dfcab4004600002714fd9cb81db7c6c38401030b00ec03a1c9fb09edb6e380010704f1b2f74000b99003c9d6c979d3fb0593a99c01a4f4a60aabbbd805f30e00f70f0a00fa341e2f044f180302020b020a07080506be01020d0222081e034c0104b5920020011719c385b246026717ddbb9422c4eed388010e09fedb8743002321fddbf00ef5cbbf800240079ebcab4400ebec06a9f5a501e6cae09200bb07ebcdda0e88b5a48000ee2cc2ce04aac9a6700301050f01060904010a041f010b121c213404621c1e045800000f0a13010f030e01180404063f065e0daac6b24301191691b0e44101460892ada60892ada385005c19f4a78c4001590cf8f5ea4708012b1bcac4d64f012ff906cf80c404da8dc74edcb3c20111818afe31100120011f0d01250f0023060406021a26620b012a02002f1a0245041f063c0cb693ec0001000289013f9010013faf190141f613014100110141ce05c1f5ea5801451b8c95c206d5a2e303a9b8a301e6cae207989a8c4999c708f5012503a6ddaf0a98d78e0590f1e905d6c1d779d3fb0eb7cdfc08f01201170f1101180f01101a2b2b1804170f19011b041f0510000124a810034e8814012e9b01260130b41201300011013004031315f9b8fe0892ada500020b80bff40b80bff30002e8afcc01d1d2d10793c8bc06c0d8a701e9cd8d010e85fac81df21c010e0f19010f2c1f4c02070bad93f0005f0223c413126783d1940383d1917000420cb6943005c704d3b79e04d3b79d8000a713b0a2bc0685dbc1010205ede3b205ede3b1000077ee9677ee950bf200f7e78be030aa06c10f01000002e50bad948e4200f7e2ece836019a030107b41302e50daac78048ab02e50ac68bcc4f0311a91302e5030106b21208af0be2ecf04701860cb694ba48ab0d8209cd8af84f000a0ac68b310f700301060202e5040107b81303dc0be2ecf848ab01ee09b5f23f0a9d010311941003dc0ac68c8e4500f7dfaa280d820bad94c049aa03dc0f02049e10000a09b5f2f04101ee020106b812019a0301079613008f0adfaaa248aa07b80f030aac1000f708c6eabc4109a6030106010a9d09cd8bc04801ee0ac68c9c48aa04d30f0100b010000a000104ca1002e5020106e01208af0301079a1304d309cd8bc848ac01eefff1863f000a000104cc1005ca07f3d33505ca040107e81301ee09b5f338aa0a9d8b1f01008a0020020aa41303dc040106f21000f7f3d32805ca08c6eaee49aa07b80f0100ae100104a81401eefff1c83602e507cbf1fa4703dc07f3d3fc48ac01eef5aaec3f0311cc14020dcc1800f7fff1d038018507cbf28048aa04d30f0100ac1003118a1402e5020106f01207b8030107d21304d306fff1d848a901ee8b1f02048010000a00020ac81000f701130106ae1000f7030107f813008f06c9f0da48ac01eedfc0e43f000a0003119e1003dc05c5e2ee4500f7f5abb63801ee06a7a0fe48aa04d30f0100d21001eedfc1823203dc020106c212019a030107f613008f05f5abbc48aa02e50f030a9410000a04c4b7ee4100f7dfc1a63600f70589f0ca4701ee05c5e2fc48a903dc8b1f0100a610000a000104b2100057011201069411002e02120107ac1303dc0589f0d248a900f78b1f0100cc10000a000311c21001fd0104b79fd65401079c1a00f7dfc1b4395700f702152f00f702172400c903009c02102800f70f0100bc100104d1ea23005701110106e612019a030107de1300010004c4b8a2574c00f70502180d4f000a1802021540000a1e0202174200c90a14006900182100f7f7c1f23f00f7000104d81000010101068e1300f7f8d0ee38009800003304b79fe4444c00f70802020a4f00010900c90419000100010200461900010f003f8d0002ee818a60000a02f7c28e000161000f8b8afc34002f00000b03d5d29443003d0000330103f8d0f60209b0948c0054c300073811000c141500010000080c0000014300010002001202060a74000a061a000804130001021a002d4b++unpackRounds 32 140 0x4000002020204bb8a8f09ae90c6e0001e000402024e002161cee2ca0001a62c02018603c800780006b9e485541600290baceabc01bec0d88f007b0e002909bceddf16a898f48b06007b02eda5d103ccbeb38f060029041f002907fd8cea0df6c4ed87020029021f002907c6b2aa1ae1f0828b00290d04e70eb6f0ef0dbfeaad8412002903f2f7a90395fbdd8f0e00520af0d7bf03e7e4b88f020029021f002908958e9625be9e8a8b0a00280f9e819d59fea57f0300520f002912818ac902898b8687020029021f00bb020054048afbc82eadaac68500290400013d031701002ba7fdbf33e0a3ce75002e01a61a12020186040695002e0000ae01003004003834a085b81387c47000350600361472050e030202700039061883e3f31482fb8b93003a03f8c2b64800425217004472060831008c00008d03004607001000004601fae6ed01cfde9780003e0ad5d98040070046081f00e50400485896d334001035c882f8058db8b105d7a8dcc0004100004d0a004e1213004f080a0530031402004f0e001434b6b4a009a1ede105a6848804dc93dd01f000470eea8eb04006004f0a1f00f500009f04004f0b8bd38d450014379d94fc0c88cebd0191ced8029f82ae01f000430013004f0f02fd022baec8ab0eafda8394001429c5d1cc400055018584c744003d11d0ef8c4000550600561014005709110100ae30f1dc9108ecc69d8f00182addc2de0197f19180005706c898ad44003f179482f2400b0104081f01005707a5dfe94f001800005705f2898801d5928304b5d5ce088efee101f0004a000f0056021f028a32b8c2c50af181db8c001723d3c8c47d9fdf7000570bdaa0d3440098dae9a631080057060802044f00420210005836adf5dd06fbcec38700181e97aef804bef9ec8000590fcfd3eb440059d09cbe31005d541b005e6c0a0c05020a0200000304b500600800ce05ca839d41001800006109e5f8aa01cef4f20880f7c011819f9101f000551cd6c1c601aba69e8000650c006618540b0c05020e070a000506c6006a041a006d04001818f0b0ba40006d9a96e40ca183fe15a1abcfb100651aeafad202b4c5c905cbb2dcc00079361b007c1008540c0c0502120997000a061000810b008000008309ea8fdb41001800008301fac9fa40009723eba2a401e49dd88c007f00008b0000630001008b0f008d0a062a008f0f10008f06009104022c010837dfc1830cb9a6898200abf5e404f4d8f16200b7f717001c22c6adfe40009707d685c94400730395e8fc40005f06f5d4e440009b011e009d081900985211060802020872000e01000100140001023ceff2ff07a8f48d9e00181d92f8c201cda4b08000240fb5cdf344002423d4f6800481e9fa05caaec509baa3a20ce6b7c501aaa2870c89b9d00aa59bf901a4f4a60db7d286589ecebe09b0948c005423f000063800000001000000001e1a1202060a00f100060602200003020402521350++unpackRounds 4 4 0x20406b1c78e61cee3f001b4010400040204f386b606f0001c01a62e01860264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2ca0001a62c020186030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q2:List Round:=FullCountInput.inputs.zip (unpackRounds 32 308 0x1602021702501204c308052f1804c2060c0a13a4ab6f03de0ecdb53818f80de48538002c0bc2b7000032e5d032e5cf3b98a413a4b002f802f60ecdc2380f00e531e5dc3f1704bb060c05d82d5f1400f20e1f02d65758221505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1020100328adc0ecdc0aa18e30de49a380b00e301000027cef66f1804ba05be2f160c3e0f00f20d0b00980e0de4954f08830bc2e13805f10a96d3380b5106003600129629ede20de49860000f080b00e30f02a9219eb0164213002d0e1f00f2a8101c02d60f05aa070b0098140bc2e94f00450a96db3804bc050036b31100f2c2bf01020021ccbe0bc2eeb900bc080f00e301001bdbba5f1800f205942f1b02d60f05ab55180a0098140a96e34f1727b0bb2900e3e31a03ca030036810100001b9a8a0a96e8a309880006b0c8470a00e30f0cff16cb80301400f3081f03c8fa101a04ba0f00f20a0a00980a06b0c14f159c05c2eb01005800e3a71802dc00003606093a15b6f606b0c660000fc2f8290b00e30f107197ac0a30160b321204d63f4610a105c2f13f0fc70590b13800f2b3c12913370488db000102138fc205c2f6c80e000590bc380d00e3010e8e9c4f1900f2bc1f4610930590b53f0dedb3cb2900e388fd290fac03baf90201001187fa0590bac8000fb3d6290b00e30100000ad2ee6f180fa2041f1b04b80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e30100000eb1dc04b3d4b10deb048992380800e30f02a90898d2321800f2048e2f460f9104898d3f1253bba32900e3891a02c7ed9d0100000bebde048990b90de003bbb0380800e30f02a806aafc32180f8003f42f1b06800f067f55180a00981803bba94f0eab02ba9138075901edc33803c60100e3d101020009a5d403bbaea50dd002ba9e380b00e30f09e3e7f420180f6b03e22f1504a50e1f06770e0a00980a02ba974f0ccaedcd2900e3f51a057d018de700020106f8c402bab802cd01edd8390c00e2010003d9d80c6f150587120203ba4f4700f0edd32f00f0c2ff2900f0018e8900480f127ee901000005bdca01edd6b7000fc38a290900e0a21f091fb6111900eea21f4700eec3852f00ee018e9338057c7f8f28057c64bd01020004b4e801c388b8000f018e9e380900de0f09bcf5c2201800ec03882f460490018e993f048f7f9928057764e128057744f301000003b78c018e9cb801ef7fa4280700dc0f029201b096311900e9ee1f4605747f9f2f057464eb280574459928090f01003c9f4600e9e5c87fa24003bf64f6280700db0f029173be211803a302d42f46057364f12f010545a12800dbc51909070027893701c48de864f44003be45ae280700db0f02904bfc2118057202c02f1a00e90f048d0411057245a72f0a623ccd2808fe27180803188101000201c1aa45aca909123cda280b00db0133c43f18057002ae2f1502b90c020502065f00e90a0a008f0c3cd33f097c27b92800db0118a3014700cd10db020001018d903cd8a7000e27c4280c00da22b40e024f16056b02862f4600e827bf2f00e818af2801e0000010fd025601180ddb0102005eca27c297000e18ba280a00da010014a24f1900e8ec1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008f901000040ba18b8b6057d001192370700da0f028d0af0211900e8d21f15055d0f02620101d503039b0e008e0c118d3e056d0e892806af099f28039c0004970100002cd21190a701ec000e94370700da0f028c06a014311300e8101f00e8b8101e03950f00e455150a008e120e8f3f000e09a72800dabd1900010000e4038d0100001f880e929401eb0009b4370800d9c61f009dda1a201300e70a1f00e7a4101501cb0c020205085f00e70a0a008d1a09ad3f01cb04c52800d9b3000239002e7b01000012a809b286000e04d2280c00d901a6083f15002d040201922c5f180001021f01cb031200e404cb2f003400043a03bd2402a70100019f005603a51f02010009ca04d08702bc0003c8370800d5010000544f1800e2681f1500e210050202045f00eb00002b55150a00890a03c13f01d3a91900d4411802c50400ce010005b003c66202ad0001b4370700d30100001e105f130001021202044e2c147f000d0d00d30600c50a17001200011f57580055460a00871001af3f00f1491800d2231801ab0100202401020001fc01b28300c556180800d001000c184f1300dd0c0204023a5f00dd0b0700d00f00d151522700244f100a0084124f2f01632b18000f04014b0600ca2c01020052540073001938170800c7010002064f1300d104020402282c167f000d1c1800c90000260a14003a02013f3738280029351308006e311f008f09002800a70817007732023638000f0000143608009a0c1f00010908008d29062f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 470 0x160202170250000d052008520c1f0b4c018701884101d385182501430e03d5d29d026f00a0851a0b3e0500a0b10222028491b8b33803a8040d0dfc08ebc0b24f01f4fa9a9b330e01c50f01a001c6f99740099f86a0200dc27cd1a403d5d2a0700010038b8b90483101b4179a84944f1f0daf0f1f2c06020bec475e2e00010f0b4e83018430083a811822012418038b8b8b5f01b8f7c2b93901b8ee81c93901b875ebf06f88b168120d7e04e3bddc4f0601b9c71f01b9a54096d9028adcec6f88b37bb1a0038b8b8e03f90010f7c2c6392d01a30f01aec21001ae002d01ace0442f2b0169040001027f01807f00d47d172001181802f7c2c15f01a7ee81d13901a7dbc5b3024900ae01b184904701a7070a10ba0588f0b04f0e01a70f060902c9a74096d90186f59c02f7c2c4e00010ee81de39290190159f89c41a5f2c0001020bca424f23015b0e0b2f0f30000199797a2000cb77171e011a1202ee81d95f0196dbc5bb3908e3020088931501780001d6b6e4571601968ff2ee3f016aebd6a602c8ce9b700312049a859c02ec82c583018d01b79aac03aaec02ee81dcb30010dbc5c83927017913ab913f0303072204b20bb0403f280001021f018c000001051b01820f05e0dbc5c33005e506007b9b11008c060171bf110181ddb9a23905f60c050fdd059dbf924f01819f150181029fc9f032efac02dbc5c6b6041b02a0ada8481d016e0f015211c4e5c04328017d020b9c3d4f21046b12020b3f070f777800754b1a01021802a0ada35f09a4070078c71005ba030078810024177f01eb85c64703090b06017005b0e7f46f88b37f02f800017501c9f6e602a0ada68910c801fafad44823016b0ff1e2b01a5f23017c0f00780b843c3004450a1718250f12d3757626003873111a01011001fafacd5f00a7f3f889390169dd002b170c43d3873704520908016d01b6e7d64f0183ae82d427e1fb5cca829406bb88f6b401fafad2700010f3f8963921016601000ea4f3ee6f1292061c07e90a020ae43c5f1800010f041f090cb402016d6b161900fc0801f3f88f5f0a4b030074e714018200016cd382f9014500748d1a016c0c02b90b069805a5f0f627e1fb12beb123888a01ea81a15396f201bcf69401f3f8940df50f000001e6abf2571d014e0f01200ce9dbe241015a0b1518460402020aca3b6f02ab0a13029e081f08e26d6e211c015516020801e6abeb7f016c0000668517032dcceead390049050146d7120303fe0f014d03b598945396f273d5a801e6abf0ee0ec701d38390481c0145a8000bbf84ba0e7f20015516020ab0375f02a50a1302980a1f0b65070705001600e50c01d3838b5f0065b91b0143971a0651000d6431f280350c450403e30306014504b8e4d85396f228cef001d3838eef023a082201420aa3df82145f20015010020a9c375f1403cb1c0401154f08980603cb08014e001300e21201cceebf5f029b0600648111028f02006495150767020fb6c783cc02a9a2c603fc9bc1b304f50b014001cff1822ce0d801cceec4be0e5e01bb988e481d0134099fe0fc4f20000102080a8c365f21013d0f028103013d031200d31a01bb98875f0010aad79d39012da31b0b1807012d0003b5070132b01e013203f5e2cc01bb988c83063301aad7aa4818012f099fe0fe085f1e03e30409fa344f1408691a022f013d0a00676846003565161200d41a01aad7a300007f005ead19012ef31b10fd7fd3e33804e30b012ecd1a012e04c9ceaa01aad7a8850625019ba5b8480c012a0f011c08a08ce6470855011b013509e02f17013902152f0631050057676865371200cf1a019ba5b35f0fd00183fdfb48005c04012985120707648efc38015503028100072c0a038d03dfb9be019ba5b6870ec00183fe88480b01280f010b07ace4da470842001c013409c6343f1404ca1a02133f04fa05062401360a1200cd180183fe815f0f9a7fd48d38108b73a7f938108b23e3dc3805ff08012ff9faae6f88b301809db40183fe86ee000f7fd49a380b01240f010706c198b0471410670f104009ac34385301317fd4933f013173a8813801316bcc97380040000122060102629f1f0131c6b9b67fd4986d000f73a88e3815012205d9a6f44f1f013109922f013102230a1f65662f012c001100c91873a8874f01316bcc9f380f2467f1280260000122a3170131cb13040131fb1f0131a7c5f673a88c61000f6bccac3815012204f8c69c4f200131f8332f1c059906032f08ee01012d61161100c9166bcca54f0df367f1b1380eee60e0c53806e1000058871605012f018af1fa01d2f8f98f012a0381e4a66bccaa700af667f1be3813011b010004aaffe06f1c012904040208de336f140376161f01290308c603012461151000c21667f1b74f0261020053cd0102340053a91808c3003dadad4705037b4886ff3f011f02d3c5de67f1bc7006be60e0da3814011903edd1fe4f0ca6001a012508c42f1501280f0a4f0001250a12013100003261151000c21660e03f0aad000053b3170119cf1a0037030119ad13025c841a011a02a6cb8660e0d87c069f004dc6be4714011703b2db9c4f08820119012208aa2f15024b1c112f000100035d636400614b1000c0164dc6b94f01943dadd7380117cf1a006600004101a192c248878174070122c9a9a64dc6bc6f067c003dade44714011602fcb6d4185f1401250f052f089032351403431202020d0202020a0708af00495f60240236011000b2183daddd4f0245040050d712023a000050b316037e005ba78a470130c5b0ce320119018bb2f801a9e3a101a4d1820b9ae43dade203f4065a003af6e44714010a02c8add6065f1c00010207fc324f140115180502024f011208100223010322050e00b3103af6dd4f000f36a4bd380048e9002a081d019bb28001c5b0cd87021d03010701cfa2d63af6e27404010036a4c8470b00fc0f06d99eaed60c4400010017010607dc303f14031a161f0109060106060e00a91036a4c34f0040f31a00faef002a051b0ad0d85cca82018fafcfa701066baba836a4c66202d8080e00fa0f0109f699a814431402130a1f005f07c22f31140312140b023f04145d5e00005b5a0d00a9143488f9005f042129fef73700360200fa9b1400010001066caa92018fafcd74010576bcfe3488fe65000f29ff84380b00f90f00bd01d393b442140031061f005f07ac2f321a0001021f030d080f01070a0e29fefd006f05072895a33704fc02003fe114031000003fb6e32501065cca8204a19a29ff8200a502232895b0371000f40101b4dc9a5f1a01020a078e2f4f14020410022f01000810020a030101030c00a3182895a94f02042385e93800f2871a002000021bcee50100008600fe52bbb62895ae62041f2385f6381000f401998cfc085f1400010f0303fe12160203021f01020610010c00003059150c00a50e2385ef4f011800003e9116003f021bcf894700230400f4a912020632e5cd010074eeb62385f4b204171eb79c380b00f20f00e90181aaa0105115022f040c020406da2e148f000d0d00f30600e514092702280100315b5c59370c00a2101eb7974f03171bcf913800f1cb1a001e020100001ebaba32e5cf0102005195fa14fe941eb79a07f402db011bcf9e470b00f10f00a76cfed4164114012f0c1f005d06c22e164006000d1c0202174f001e100702020603047500ff0a0c00a2121bcf974f003d0214003cd31100110100efb91500210200efa3f90100025195fa1eb0a9289bd21bcf9c02f3000f17e2e0380b00ee0f009759daa4044113002f06020402020406ac2e9f4700fb17e2d93f00fb14abc138004f0100ec9d1500230000ec8b00023600fb4dffc617e2de62000f14abce380b00ec0f00964b8ce4301900fb068c2d3f190001021f004e595a00000057640b009f0c14abc74f003f0214003ba51100400211003bad140001000de3e3000032e5d032e5cf44818214abcc03f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac4130001020402060c05f22d8f++unpackRounds 32 433 0x4000000025000289eb6a001a4f4a674010028061f00ecb7c7f303a8a393740500270f04be0400272cc2ce07ebcdda70010028041f018a0412002a0a98d78e04a5e4bc84002c44ffd63200300ea0040c4009690001c0068cadd50280c6e58100353bd9f033003c06003e0e8e05080302067400db03008dc8b0b079d3fb0efcb5d64edcb379d3fb01f400470a004812150049070a0530022a0200f102004b06000e0d95eaf679d3fb4edcb3a0004802848aa040004e06004f06020e86080a0502089801e30500500197eeab4999c70fc5cf9e03a9b8a301e6cae005c2eb4999c70af51000520f022103019b09d5a4eb02ee92cd8500130b8f8ca040005701dbe78d43004104b3eec8400057801500581017005909060832031001022101d10e8a99fb01c6e2c28700160ae0988a2ef49670005c90dc9d34005ce8e32101f33fb9f3e04c00630e860a0c05020c0200951dea01046b0416006a04001705ecaaac40006a4999c703bcef8206cfd4ebb0006308adf7e879e4be700076d41e0079180dee0b0c05021204991279050a4a0600820285db9044001700008005a2e1f403faee9580008e0b81e58447007f2fa3a73000650004008a0f008d121c00900e0c05021451012606110291041e00923cc4e0099dfefa6baefea8001acfaac93cc4e0650091018d8ada6e9bf570008a0390b1fb3cc4e0039eaeb2b40300940f0095041e00961106083209850318bb050098020ec992c95bb3c38d0015cef6a06baefe6000bc0aa6b1c04a009e0696d034007dd299f8340421cfa5d830009fd41e0100a00a1f00a1121500a10e15006e0204013105c102082e0256c7da8a310038ecf08403cdb59a70002203019f0300aa01bed6c202a4c9f303ee99ae029cf6fd03d5c1993cc4e00193a1aa74b2c507b1abf413f000b5d61e00b63ab0838c4400bc0416002f0dec133300c01400010b0e0b6500170100c40200c504062e00c803001707ecf0844000c7000025038d9ee34300240b8ae8cc35d6c603d5c1973cc4e005ebcbee06fbb89107f000dc05f29fc83cc4e01eeee463d8e8da0e00d70f01d0d41000db020a02060dda177e01d71c0003024505ab041002f80c0d5104022e00e535d8b54dea9d6000e600004c00002305bda54dea9d6400e535d6c605acabaf7000210300fd029dd0a84dea9d07828bec018fece7020502b9f7a06a91957000bb01918bf902c2cf80801200f2011f0500f50f0caa0a0dce1b065106500a0003044e00b6020a0ebb020610eca097019ce09f08bb09c3da9c03f5c6dd8001230ce1d2e4058ff2f18900fe080123069b83c84282857e00fe0183af9b4800b481949774b2c505a789e4a414010a010035d0c1d66f08011108020dce1e5f0256021a2e0fe90d101896000708300f011a0a1f011f7980d6199e8661012043a8a03000250382a6f9199e867301220001650300250401390004510ad3f2c602d7e3b589015903a0ffc403a6bce984011401b6c884199e86188ba374b2c504b5abe053a7c41eb6c008f31c0137011f10013c06140db4225f02a60e0600151013520c0f014b081f00e900014b030017058aeb9e40014a0000260492bff3430026ffccc83101494dea9b30002607b3bfb744002601fcdec3430856c3d9cc05bc9e9971002804b198be059dde87830169a502cb9cdb580019058395fe4002d743a8a01dec9563015095d7de351e015b011f0801600f0e090a042a0165270c200b069e10062f16400b0c00090208611201740f0317138281c71798a36f88b3a3017401b3f8fd4000252396a76f88b36401740001b804037a0709ab06bbf88e4b03790a019395d8d638019606f8dbc201f9e48886032926af8a188ba302cb9cdd0188fffa02c8bdbc04e3dc914dea9d068581aa0ef71c018d0f018e318c89b0470a01970f018e0db42c0c4a0b034e16020211145f12c700035b6b1719078f0f01360214d0b5bd01d9b7c95396f207a3aad201f1019d000f2be5b5cd5396f20c988bfca4019d01ffa1ab40002504e5d6e5440cb904f9d8e84905ec0801be02d3b9b04b019b0007f80888f4bc4301e60005bf2ce7e76f88b367019e0001b807eef5b24d038a00019f6cc5c9330380abecb81ccf8d92702701aae81f01ae1a151801ad0a1f0f8b020d9a330802020a80000101120a4a080005020400017f1b01c70f059332e5cf0006cfefca0486b19dc501dd0d9384ea07c69fc78a01b80601dc018aaf9c4e0708b805e6f1d2048cdf838f063606b28aa44401e5a604bdbad25a0166048cdf814001e4ad08d584925e01e40201bf1bfda73001c0c2ea28016004bfa4da402801d60f01d92cd4e9c8451901e2081f04089a36251d04080f0d440b1900010f016b0202010592fcf95cca82ae02050000078be1f6610dbf00020b6201ae82d44f020eedaabc30050fe003c3e4844f045203e4f0b4460481070e021706bfa2e24f02490403f2a812021897160002180993d382668edf4dea9d01929edbef08ce83c2d401b883f87038020f011f2e021608020602060d803f8f021d00210461180200000f02020c0902020603df320ab002122f022eed1106f441f1ce310206fd01dcc8f24f0731d9f29a3107095805c0de984f023b01ccb1804704bd06afe6cc4a020b00020d9f04a6e3ae4f04be0a023abf1a023a06fb93ce4c01da000444f0889e02e9979502e6a9d1199e860380a19802939ec507f001d904c2c0be02cff5b503b4fe8cc444023428dc98d04f32023f0d80460502186f02441514000a1e12000c0413170b410e03020205066f2c04aa0f01a80e000005c5e2f57e024bc11409470000f4811405094d03f4ab9a4f04a502b3fed44704d0070f025305e982d44f04cfd7180a0b6408bdb2f44f0284818ba2331002540f022d02e6a9cf199e866d82d2a006daf2cb88350903d2b7de010005c5e382904902432586c6b01202067f32024b041f00080cec4e0d40000a0006841510000a1e111f048f20050202135f07380d1006de01a92836085e060e2f08b20000eccb120250a5180001030250b7f12206fc05f2d3da01fea8bf4096d7bb0b1003c7b7ec4d027d4096d7380b0b0b07c2ba864f06f98619003006024e06a3c9a403e1a2bd8e024c02d783f44401ed9aad843801ed00024702e2c7f27980d4199e8602f2a6d5000a0589f0d6414802418e1f02490a12000a013602430612020ccc536f0001042e01f40e0b2f048d0502020201a701a8820140a5143103de0f024600022300ddad1600ec021500dd9310035a030250dfe8df038187f273a3a84096d9d20b0251aa85a83f06c4991a03025103a194a84f022002ea88e04017025006cbeac04f01f230abe25396f24096d9199e8601e09700f7024003f382cc45002e04dfc1b84546023721fbbba24f000a0615300239041f000e0ccc5532024104143102420c02020005066f005c01a301a40001a1763301940804dfc1b35f0010c4b89b38022ed51b00090000c202a199ef440472bf1a047203022f07cd84804e00300404730e022e03b4cff202fa9a998e04720a05022e03e598f04f02030183cd9d43021701e0d4bc04dfc1b68405b304c4b8a8473c0221c41f00ae1f83f8de18510045043102260402020e02020cb25414af2d000d1c022f01ea081704a69b019c36011799123001830204c4b8a15f00010300c7dd140214e51b00090000b602c6a299018fafcd8404400607021707b4f53f002f00043f0a060216048cfaea01ea819f8f0216b889a474a59f27e1fb9006021703dc9ba40186a0d86f88b30181b3bc04c4b8a604ff0374000004b79fea663c0206dc1f020f0612390001021006020c9a52168f20000d1c0202174f000d1a00001145000103020895019632020893152c015d1604b79fe3000001029f00b9ef1701f50103d5d28b006700b98ad9025195fa018bb2f801a9e3a1e90901fd03e9c6be27e1f97f02290001da02c9a7300a01fa0688e8d627e1f94096d901ffa1ad01a9b78003ff0501fb04b0cf9604b79fe88f0010f8d0fa393801eb1c95f7820e5f380001020c9a4e4f2f01a90a000702060003028f0056018d018e40006d8b1529014d1403f8d0f55f00d80000af97170010011400af8afb0231009f0100019af99b01a9e39f01a4d18201f9faae03f5002aa9a2c603fc9bc1018fafcf0101c5b0ce01c5b0cd005195fa08d9849c02c9a54096d913f0003002c8ce9b47002f049a859c02ec82c727e1fb029fc9f004a8a5bc01a9b78209ea8402fa9a9b6f88b302ebd6a604cbd401ea81a15396f202d4f4f403f8d0f80000002bf3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462350001020c864b4f++unpackRounds 32 13 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f00ece010200020205a1cbce018ffbc009f800180a001a02c1c6e642001d44ffd6de1a0eb402029000200410002102fbc2b44300250100260ea2030442002739fbcd01aaa2877709002803f080a8038991fb8f050028060000000202020201a0b1d30287a08001a4f4a604a5e4bc1ccf8d92010044ffd6e01a12020ea00419ff++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f00ece01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q2 : Segment.Describes 6 13 1330644130 1417710524 12 (result 6 13 plan6q2).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q2 : Segment.Describes 71 13 1330644130 1417710524 12 (result 71 13 plan71q2).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value2 : ones 6697415 (unionWord (result 6 13 plan6q2).2 (result 71 13 plan71q2).2)=6682928 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual2 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+2))+87))).card=6682928 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=2) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q2 good71q2 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value2
end PrimeFourthUniversal.Cross.Split87
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card=6675041

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card=6628461

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card=6646449

private theorem add_counts {v3 v4 v5 : ℕ} (p3 : v3=6675041) (p4 : v4=6628461) (p5 : v5=6646449) : v3+v4+v5=19949951 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  exact add_counts (v3:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+3))+87))).card) (v4:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+4))+87))).card) (v5:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+5))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q3:List Round:=FullCountInput.inputs.zip (unpackRounds 32 198 0x20a020204504100e70a96943f00f3b81306510de4883500e70ecdb637008713a4ac38a0039c06aff23f00e70a96b231001d0bc2dc350e590de4903700870ecdbc38a00e5705c2a43f000a06b0903100e70a96d63502b50bc2e437016f0de49638a002b5058fe63f00aa05c2c03100e706b02511d40a96dc3802b50bc2ec38a002b504b3803f02b50590843100e7c2e426048306b0bc3702b50a96e438a004830488be3f002204b39e3102b50590a835081605c22708f806b0c239a10c7fbada2f02de88dc22048204b3c23500e70590270b9905c2f439a001ce02b9c83f0d5abaf8220d5989802600e7b3ca2801ce0590b638a0039b01ed823f00e702b9e63101ce03bb9c350d518986280e30b3d229a001ce01c2b43f055f01eda03102b202ba8a3500e703bba43701cd04898e38a00479018dca3f001801c2d231039401edc435047602ba9237008803bbaa38a009c07ece2f039b8de622056201c2f6350a9d01edcc37047102ba9838a001c964a22f00097eea2100f28a1700e4c2fe2800e4ed19a0054f0144da3f018a64c021046d7f8e25054f018e923700e3c38629a0046b3c842f000944f621054d64e42503897f9627046b018e9a38a001c426ee2f046a3ca22100e2459a2500e264ec2700877f9e289f054c0117e63f0391278c2108ca3cc625046a45a227054b64f228a0038810be2f0016188221001b27b02508bf3cce27008645a8289f02a6010dc23f07e710da2100e218a62501c427b827024a3cd428a000e208de2f01870dde21086b10fc2507bc0118ae3600e227c028a0038503fc2f00e208fc21000d0100070e8220045600118436038318b6284900e20f0d053e0f2400e202f22f00e1049a21038109a025045f0e8a270087118c28a000e1601f000903902100e004be2500eea81800e00e90289f01c00f00087e1300e003b42500e004c62701bf09ae284800e00c1f00010900b3041a012c02181b00e01d1f00080103e80211000701a220001e00035703ba003302810104ce367300df0f1800010200413f00e702028401422400ecaa18035bc2194800de0a1f00dc02152400dc02172400b10c1302d1531b1600010200493f0010231101a501002433020d4a17008701b0020054581800d5101f1700d32c1f000a16111400cd0000473f1000010f000b2b12000c0101360600c12c120079500228000838111100bb0f000a021100b52a0202154f000a041c2100b30000900a130129000035364b00243310060001021f0080090025009a0816006c320228000c14150700910f000a06022407008824062f006c17021a3500010300751d1e2900151b10004c0d1a00290212000a0213000c1002123500010000080c130058121a00070412000101004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 210 0x204060202503507b30f00fa06d4cf9b4e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af00fa8fe7b93f000b00010790100109ca1800faf7c2ba3800fa038b8b8c48af00fab59a8f3f000b02a0acf0410109b41800faee81d23800faf7c2c2399d00fa0f01f4bc9ccb3e00fafafa2213530001099415004b03010abc1300faee81da395000fa020a2f4302df02012f00fac9e8ef3100b601f3f7de4100fafafac03602da03010a9c1302da02dbc5c4485000fa04062f1802d156532f1600010f003f8e07dd91d15101e0e6abba3200f4f3f8823602ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060a2f1700ec2d1f4702c4ccedf03f0a0f01d382da4100ece6abde36114501f3f88a4702c4faface399f07560f00f5b810000b0000f98e10092201d382fe45066b0300fce413075201f3f89248a101d8aad6d43f000bbb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e44f00ecaad6f03200ecbb97fa3600eccceeba3801d7d3838c399f02c10f00f4b21000eb9ba5803200ebaad7963601d5bb98823802becceec039a007427fd3c43f00f583fdce3203a5019ba5a64500fa9e1a00eabb988839a00e7673a7ba3f04937fd3e2310d8f0400f8f410026e0300f9ae13065501aad7a448a000e96bcbd83f001873a7d631001e7fd486350028021200f8fdfc2200e89ba5b439a0039d67f0e83f000a6bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f000a67f1843100f5981700e773a8823700e77fd49638a000e74dc5ea3f019060e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e70000f38810056a60e0c635065167f1b03707386bcca838a002b53af68e3f000a3dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f43f000a3af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488aa3f000a36a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f000a3488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b52385a03f01ce2894f83100e729fef03502b53488f43702b536a4c438a004831eb6c83f000a2385be3100e728959c35048329fef837016f3488fa38a004831bcec83f0018011eb6e64002b52385e2350028021200f6a212048329ff80389f01ce0017e28a4f000a1bcee43103aa1eb72500e72385ea3801ce2895aa389f01ce0114aafa4f00f117e2a83101dc01001bcf8a5300e71eb7923700882385f0385100e702152f00e702172400ba03008e02102300e70113a3de4f001814ab96310050011100f5cc1101820300f692120001001eb7374900e70a1f000a1602021541000a041c0202175100ba0a14006000181b00e70eccee3f00e713a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c8014f000a0ecd8a00015000f59c1500420300f6c21200e717e2dc384700e7020c2f00010900ba041a0001000102004618000102000bc29c5f00080de3e431004b0ecdae35002100000a13a4a433003800002e0114abca0200547300083811000c141500010000080c000001430001000200021054000a061a000804130001021a002c4c++unpackRounds 32 315 0x6020406020202020406a00906e04498e78d4f00180000a219f3b3aa4000ba9317017aa52c9a8ac005caaec509baa3a20dfdcde701aaa28506f300960fb5cdf5400072002500a2080202084f03550005020443055b0000a5081e00a804ece9c810ddc3c88400a80000ccc71300cc1ee48ea04400a810cce4954400a815fca734008401e49dd611fafccc810800b41e1f00b74e132e00ba0000d7120121037b010adb0202890e00954adfc0c14000180000c014b2a9aa4000d8a91700240000c023d08aa201aaa2870c89b9d014a1c9f701a4f4a805f000b41793bdc94000d4a518f6c1f653009c0000c8058888d2400a00cb011f00ce0d00bf063c16064001c61102100b0204067701cc0705bf0404044d8cc9f57d0018019883e64000da0001e595acdd3500240000300000d900002412d093841ae8a3ab07ebcddcc000d1c0c6fd3100d5ac94a53100dc0000fb04c3aac54000b103ac94a306f78d923e84f4b000ec381e00ed011800f1041a00e8060206043819087303f8120f2703e10104043b170a02f352c1eeed4f0234aaaef00bbec6c270021da91701178c1600f019eecfaf4800f0000113c979d3fb07e696e413a195aec300c9019ccd954400a602b2c0a779d3fb03a1c9fbb400f00aabbbd861cee2cc800f00f00c122f0900f0361f00f114020202135500d0100102050204611001f9081f020109d298e041004a0ae7b3bf79d3fb02fa9ae21faaee8400f4002714fd9cb81db7c6c503a6ddadc401060700ef188d91b009edb6e380010a04f1b2f74000bc03c9d6c779d3fb0593a99c01a4f4a601adf9a208fdc2b608f41100fa0f0a00fd341e2f045b1202020b020a07080506ae01050e022808042e022604b6f784410117a300001382ad8a74002717ddbb9422c4eed579d3f9b4002309fedb87400023cf80c43100f6000118079ebcab4400eea9f52400f20100f907ebcdda06bba1b207cd93f2c000ed2cc2ce04aac9a6700601080f0109011803010d041f010e121e213504691a1e045f00000f0a1316011704062f03678c03fab2a452011c0fd0d8bc4101490892ada54500c508aaa5b60cb98fec80015c06d5a2e34708012e11b1edc84f012e06cf80c604da8dc74edcb3b30110818afe311501230f120128060406021c266f18012d0f0f02540f012f0385ffde4a0209000142ce1001420601448e170144f411014405c1f5ec4501480ca4c5b803a9b8a301e6cae007989a8e4999c704f9012803a6ddaf0a98d78e0590f1e905d6c1d779d3fb0cf8f5ea01bed8920cf015011a0f10011b0f01131a2b2c0b041e0f03270000281e13bd02b2d83f082a00012f8811012f0201260131f2120131b2110131021201369600000b80bff60b80bff30002e8afcc01d1d2d10793c8bc06c0d8a701e9cd8d000892ada405f3cda21af64c010e0f0c02080f25010f041f0110fcffe232011b00011dc400000383d1940383d193b008d7000119ac000004d3b79e04d3b79db000a70daac6fa000105ede3b405ede3b1000077ee9677ee9507f309a385dbc207e1b0a0701f00f80f1900f92c1f4d04dfaf952f02ec0bad948e4200fae2ece83601a003010ab41302ec0daac78048ae02ec0195f7be4f000b0adfa93102eb030108b21208c70be2ecf047018b0cb694ba48ae0da91cf6ea3f00f90ac68b310f9e0301080202ec040109b81303e60be2ecf848af0daadec42f00f9cd8b943203e70ac68c8e4500f9dfaa280dab0bad94c049ae07cf69a9ef3f00fa09b5f2310abe01120109b81201a003010a961300920adfaaa248ae01f401bcc0e14f000b08c6eabc4109c4030109010abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f001a000107ca1002ee020109e01208ca03010a9a1304e209cd8bc848ae01f402b0a3874f000b000210cc1005dc07f3d33505dc04010ae81301f409b5f338ae0abe8c02e6a4815f00fafff1a43203e8040109f21000faf3d32805dc08c6eaee49ae03e80388f3df4f00fac9f0a83201f4fff1c83602ee07cbf1fa4703e807f3d3fc48ad01f48c03bae99f5f00fa000107cc100213cc1800fafff1d038018b07cbf28048ae08ca03eab1e14f000b0001078a1002ee020109f01207d003010ad21304e206fff1d848af01f4a6a48d3f000b000210c81000fa01130109ae1000fa03010af813009206c9f0da48af01f4d0d3a93f000b00031a9e1003e805c5e2ee4500faf5abb63801f406a7a0fe48ae04e204ebdcbb4f00fadfc1823203e8020109c21201a003010af613009205f5abbc48ae01f404f8f4f94f00fac4b7f03200fadfc1a63600fa0589f0ca4701f405c5e2fc48ad03e88c05b7c3e75f000b000107b210005a01120109941100310212010aac1303e80589f0d2489c00fa0f01f405dac2c14e000b00031ac21002030104b79fd654010a9c1a00fadfc1b4395a00fa02152f00fa02172400cc03009f02102400fa011f00faa589d131000b03d5d1ea41005a01110109e61201a003010ade1300010004c4b8a2575000fa04062f000a1602021541000a041c0202175100cc0a14006900182100fab8d29b0100026f0107d81100010101098e1300faf8d0ee38009b00003604b79fe4444f00fa02020a3f00010900cc041a000100010200461900010f003f8e06c2938551000b02f7c28e000161000f8b8afc34002a00000b03d5d2944300400010002503f8d0f6020009b0948d09b094e2e300083811000c141500010000080c00000143000100020002060a64000a061a000804130001021a002d4c++unpackRounds 32 142 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a612020188030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f010e0100c9048afbc80ff7ffc48404002b061f038f0412002da7fdbf15aaf8cc1eb5ab82b1003095b412020601827704400000b802007101003f15fde1fa1ea2a3be1387c4b000380900390e740506020260003c0614003e1990b3be1cb7cfba84003e03f8c2b6400046521a004874060431009400009503004a040056e5cf862fe2b3f201fae6ed01cfde9700f100420ad5d980400a004a041f004b0303802c86deff41001400004c2bcdfec2058db8b105d7a8dcc000440000500d00510c13005208060204025000520e001809fa84b640005209a1ede105a6848804dc93ddc0004a0eea8eb0400900520f026d0002dc36ba9bb94a00180000522abcafea0c88cebd0191ced8029f82ae01f00046001600520f01620500540ce0e5921ce4ecba840054018584c744003c11d0ef8c4000580c00596e092600b406005a079dd1ac22a880a08e005a06c898ad44004203b0d18413e3b1ee800e010e061f005a39dea2af4c001800005a23eee6d401d5928304b5d5ce088efee101f0004e0016005a021f02070b00b605d6eaf81cffbdec85005a0bdaa0d34400420292c2e11aedac88800b005a081f012a0100bd0a005c01e1b7e020f4f18484005b0fcfd3eb44004403d9a99520a9c5d480005f541e0060680a0602040a000003040102c50062023da9c4a15700172fecba22a6bcaa01cef4f20880f7c011819f9104f0005700006324a59df401aba69e800067361e006812560b060204040a0005060102d6006c0419006f0000172fecba3000709a96e40ca183fe15a1abcfb10068cedcad22b9d6fe02b4c5c705cbb2dc00f1007c38012e007f0a08560c0602040686000f02008404042a006c41c9d0df4000180000861abb8dfa40009ec917001800001020d5b9a840011405caaec34000760000620004008e0f009004062a00920f1000920900940402043e00960b94b1e413cbeb8e8400960000baf71300ba1fb0c58244009607d685cb4400960000a200005ef5d4e43104009e0f00a006025411080202088d000f02000100140001024498e78d5e00180683ffe818dc9d8a01aaa287c000240fb5cdf340002401e49dd625f2c2a405caaec509baa3a20ce6b7c701aaa2850c89b9d00aa59bf901a4f4a60395e8fc0aa1e98a61cee2cc0009b0948d09b094e22af000073800000001000000001e1202060ae1000902110003020402064e1360++unpackRounds 4 4 0x20406b1c78e61cee3f2019c010400040204f386b606f0001c01a61401880264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020188030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q3:List Round:=FullCountInput.inputs.zip (unpackRounds 32 305 0x1602021702501104c302072f04c20c0b009f0a13a4ab4f03de0ecdb53818f80de48538002c0bc2b70032e5d032e5cf003b98a413a4b002f802f60ecdc2380f00e531e5dc3f1604bb060c0205d82d6f1b00f257582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1020100328adc0ecdc0aa18e00de49a380b00e301000027cef66f1804ba05be2f160c3e0f00f20d0b0098100de4954f08830bc2e13805f10a96d3380b510600368f02010029ede20de498a0000f080e00e3010000219eb0167f13002d0c1f00f2aa101c02d60f05aa070b0098160bc2e94f00450a96db3804bc050036b31100f2c2bf00010221ccbe0bc2eeb900bc081000e3011bdbba4f1800f205962f1b069e0f05ab55180a0098160a96e34f1722b0bb2900e3e31a03ca030036810001001b9a8a0a96e8a309880006b0c8470a00e30f0cff16cb8030140120061f01e4fc101a04ba0f00f20a0a00980a06b0c14f159705c2eb01005800e3a71802dc00003606093a15b6f606b0c660000fc2f8290b00e30100001297ac0a7f170b3204d62f4610a105c2f13f0fc70590b13800f2b3c12913370488db000000138fc205c2f6c80e000590bc380b00e30f01ae8e9c201900f2bc1f4610930590b53f0dedb3cb2900e388fd290fac03baf70001001187fa0590bac8000fb3d6290800e30f02a90ad2ee32180fa204a22f1603c80f0fa10c0e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e30001000eb1dc04b3d4b10deb048992380800e30f02a90898d2321800f204902f460f9104898d3f124ebba32900e3891a02c7ed9d0001000bebde048990b90de003bbb0380800e30f02a806aafc32180f8003f62f1b06800f067f55180a00981a03bba94f0eab02ba9138075901edc33803c60100e3d100010209a5d403bbaea50dd002ba9e380d00e30104e7f44f180f6b03e42f1504a50e1f058e0000f20a0a00980c02ba974f0ccaedcd2900e3f51a057d018de700020006f8c202bab802cd01edd8390c00e2010003d9d80c027f16066d03bc2f4700f0edd32f00f0c2ff2900f0018e89380bd97ee9280bd4bdca01edd650000fc38a290900e0a21f091fb6111900eea41f4700eec3852f00ee018e9338057c7f8f28057c64bd00010204b4e801c388b8000f018e9e380b00de0101f5c24f1800ec038a2f460490018e993f048f7f9928057764e128057744f502010003b78c018e9cb801ef7fa4280900dc01000001b0966f1900e9f01f4605747f9f2f057464eb280574459928090f01003c9f4601b6e5c87fa24003bf64f6280700db0f029173be211803a302d62f46057364f12f010545a12800dbc519090700278b020100028de864f4b703be45ae280900db0100004bfc5f18057202c22f1500e90c020502065f048d0411057245a72f0a5d3ccd2808fe27180803188101000201c1aa45aca909123cda280b00db0133c43f180570029e2f1502b90e1f03a10000e90a0a008f0a3cd33f097727b92800db0118a3014700cd10db020001018d903cd8a7000e27c4280c00da22b40e024f17056b841f4600e827bf2f00e818af2801e0000010fd025601180ddb0001025eca27c297000e18ba280b00da0114a23f1900e8ee1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008f900010040ba18b8b6057d001192370700da0f028d0af0211900e8d41f15055d0f02620101d503039b0e008e0e118d3e056d0e892806aa099f28039c010004970001002cd21190b601ec000e94370700da0f028c06a014311300e80e1f00e8ba101500e810050202045f03960700e80a008e140e8f3e000e09a72800dabd1900010000e4038d0001001f880e929401eb0009b4370800d9c61f009dda1a201300e70802040201a66f1401cb0f04e305082000e70a0a008d0a09ad3f01cb04c52800d9b3000239002e7b01000212a609b286000e04d2280b00d90101a8084f1603851201822c4f180001021f01cb031200e404cb00014f010103bd2602a70100019f0056043a1d00010009ca04d08702bc0003c8370700d50f027854101800e2681f1b00e257582f002b55160a00890a03c13f01d3a91900d44118000101033405b003c64702aa0001b4370600d30f02671e10201300e0120204024e2c147f000d0d00d30600c50a17001200011f57580055460a00871201af3f00f1491800d2231801a90100202413000efc01b23000c556180800d001000c184f1300dd0a0204023c5f00dd0b0600d0081f00434f502700244d100a0084124f2f015e2b18000f0401460600c82c00000052540073001938170800c4010002064f1400010204022a2c166f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 468 0x160202170250000d052008590a012f1b80018701884001d385182501430603d5d29d026f00a0851a0b430500a0b10222028602bb9bd54703aa040d0e0707ddc4924f01f50309b2000e01c601a2ca964f119986a0d85396f25cca822087a203d5d2a001f00010038b8b90483001b601179a84965f0dba012b050e06020a0be4476f2e00010f0b56830184300840811822013302038b8b8b5f01baf7c2b93901baee81c93901ba06e3bc02a9a2c878120d8801fabafa4f0601bafb1f01bad71901ba95eed46f88b40ca8ec038b8b8ed10010f7c2c6392d01a4011f3201af02180bca445f2a016a061f07bd7f01803000d57d172001191802f7c2c15f01a8ee81d13901a8dbc5b3024900af41fbdc3701a8040e10c8029fedce4f0b01a80f0182c9a74096d95101a204818fb802f7c2c4800010ee81de39290192159f89c41a5f2c0001020bca424f22015d100d2f0f3a00019b797a2100cd77171e011c1202ee81d95f0198dbc5bb3908eb02008a9315017a0067aeb047170198a6f08c02ebd6a602c8ce9bbf0316049a859c02ec82c727e1f9b3018fb79aac02fa9a9b02fdc58802ee81dc00f10010dbc5c83927017b13ab913f0304062204b3020bb0404f00010a1c1a1177782f00bd75171b01091002dbc5c35f05e806007d9b11008e060173bf1101836eb0ee3805fc0d0fe1030183b4bcb03e0183f4150183029fc9f001c2ffef01f5ef9c02dbc5c601f3041902a0ada8481d016d0f015111c4e5c04327017c02080b963d5f046c0a24178400777800755f1a01011002a0ada35f09aa070077c71005be03007781002417737bfd9237030a0909017002c7e5924f02f90301746dace602a0ada67910c301fafad44823016a0ff1e2b01a5f22017b0f00780afc3c31044a0a17181e0c092f0f5b00757633003873111a01000e01fafacd5f00a6f3f889390168dd1b06e601007682d7250456060b016e03c981f64f018527e1fb5cca806f8883016e65eeaa01fafad2700010f3f8963921016901000ea4f3ee6f128a021f06b70a02040ae23c6f22053c0000033f0a5a0201706b161900ff0601f3f88f5f0a52030077e714018500016fd382f9014500778d1a016fae1e02bc07069e06c3bfc812beb123888a01ea81a15396f201ae82d40ef3c001f3f8940df90ef70001e6abf2571d01510f00d80ce9dbe24121015d020c2f148cc83b2102ae0a1302a1081f08e66d6e210158051600e901e6abeb4f016f0000698517032fcceead39004c050149d7120302be0f02014d04fac8e25396f273d5a801e6abf0ef0eba01d38390481c0145a8000bbf84ba0e7f20015514020ab2375f02a40a1515d90f0001006b281600e50e01d3838b5f0065b91b0143971a0652000d5877f1250171b06f88b302a9a2c68406014503adb1e05396f228cef001d3838eef0239082201410aa3df82145f20014f0e020a9e375f1403cb20032f03ca0d014965151400e11401cceebf5f029d0600638111029102006395150292000b3ef0a69203fc9bc17504fa0e014202bef9b62ce0d801cceec4be0e4f01bb988e481d0137099fe0fc4f20000102060a8e365f2101400f0282030140031200d61a01bb98875f0010aad79d390130a31b0b0c070130cf1003b8080133b11e01330585929c01bb988c84062c01aad7aa4818012d099fe03f1107021b013809fa343f14085d1a02023f013a0a00676845003565161200d21a01aad7a300007f005cad19012cf31b10f22ebde938015408028500012c0217012c04c9ceaa01aad7a885061d019ba5b8480c012b0f011d08a08ce6470849011b013609e02f15013a1c02153f001806150057676865371200d01a019ba5b35f0fc70183fdfb48005d04012a851206fd02de89aa480159000281000131fc1b038a02bae8bc019ba5b6880eb60183fe88480b01280f010b07ace4da185716026b0f0137c634261404c1180202134f0a8f07082301360a1200c01a0183fe815f0f8e7fd48d38107f73a7f938107f23e3dc3805f108012bf9faae6f88b301809db40183fe86ee000f7fd49a3816012106c198b0045f1f003509ae343f53012e7fd4933f012e73a88138012e6bcc9738003d00011f5dbf2401025c841f012ec6b9b67fd4986a000f73a88e3815011f05d9a6f44f1f012e09922f012e03220f2165662f0129001100c61873a8874f012e6bcc9f380f1b67f1a9380f1b64d0aa38012e021007012ecf0003a7c5f673a88c9f000f6bccac3815011f04f8c69c4f20012ef8332f1c0591051f0bf402012a61161100c6166bcca54f0ded67f1b1380ee860e0c53808e10077eac64701012d018af1fa01d2f8fb8f05ab0381e4a66bccaa710af367f1be38130119010004aaffe06f1b01270404020208de337f140371161f012702049204012261151000c01667f1b74f025d020051cd0102340051a91808bf00018883a057025406011d02d3c5de67f1bc7e06b860e0da380b01170f011803edd1fe4503fe001a012308c42f1501260f0a4e0001230a12012f00003261151000c01660e03f0aac000051b3170117cf1a089d00169fcc4702580b011702a6cb8660e0d87a069f004dc6be4714011603b2db9c4f08830119012108aa2f1502491c112f0001000359636400614b1000bf164dc6b94f01923dadd7380116cf1a0065000040598bc034045f0006012124d8a44dc6bc6f0680003dade44714011502fcb6d4185f14012d0f0065903226160340020d02020c090a07089f00485f60230118011000be123daddd4f007e04004fd712007300004fb316003401004fc515012e01c5b0310117018bb2f801a9e3a101a4d1824886ff53a1e43dade206f1065d003af6e4471301080102c8add8066f1b0001020807f6325f14011312022f021b08110221020320050e00b1103af6dd4f000f36a4bd380046e91a002a050102cd1103240001c5b0cc09f2883af6e2ba04050036a4c8470b00fc0f06de9eaed60c441702460f055107dc303014031e160b2f01310200325d180e00a91236a4c34f0040f31a00faef002a05200ad0d837021a03061afa6baba836a4c67102dc080e00fa0f0109f699a814431401080a1f005c07c42f3114031912020b3f0013000519005d5e00005b650d00a9163488f9005f042629fef73700360200fa9b1400010001066caa92018fafcf0284010476bcfe3488fe64000f29ff84380b00fd0f00f201d393b4421500360f005e07ae2f32190511041f014e02010759150d00ac0e29fefd005f050c2895a3370501020043e1140315000043b6e325010a5cca80018fafcd0193d0ea29ff820000f402242895b0371000f70101b4dc9a5f1901050a02078e2f5f14020510022f01030810020b030104030c00a60e2895a94f02052385e93800f5871a002300021bcee5560306fa1000ffcd0185a1842895ae81041d2385f6380f00f20101998cfe086f1501010f005b06f420150201100209020202067f010a00003059150c00a30e2385ef4f011600003c9116003d021bcf89005702f039b3d01eb0a932e5cf02010074eeb62385f403f704171eb79c380b00f20f00e90181aaa0105114022f041f005c06da2e1440000d0d00f30600e50702a50300315b5c59370c00a20e1eb7974f03171bcf913800f1cb1a001e020124003c950001025195fa1eb0a933aebe1eb79a01f002db011bcf9e470b00f10f00a76cfed416411301000c1f0100c02e163206000d1c0202174f001e0e0207020805067500ff0a0c00a2141bcf974f003d0214003cd31100110100efb91500210200efa3f90001005195fc1eb0a9289bd21bcf9c02f3000f17e2e0380e00ee010059daa4046f1500fc0402020406ae2e7f4700fb17e2d93f00fb14abc138004f0100ec9d1500230000ec8b0032e5d25600fb4dffc617e2de60000f14abce380b00ec0f00964b8ce4301900fb068c2d3f190001021f004e595a00000057640b009f0c14abc74f003f0214003ba51100400211003bad140001000de3e30032e5d032e5cf0044818214abcc03f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac4120001020402060c0205f22d9f++unpackRounds 32 452 0x60000000202020266eeac01a4f4a600f0050028021f002804c3aac508e98f828b0028061c00c405dfeb8707ebcdda830700280f005c02002a0a98d78e089890a70cbdf4b001a544ffd63300300e9c20029500015f0612003502fa9ae20c829af43bd9f0b3003b06003d0e900506441d62020273088cf4bb43004c0fcb928a4edcb379d3fba200460a00470c150048070620022803009c02004a0200114edcb330004a79d3fb4edcb3600048028420051708004f06020e88085801da0001e20aed93974999c77a00510de4c7aa03a9b8a301e6cae005c2eb4999c703f00f00520f022004005409006b09ae84ac44005401dbe78d43003d04b3eec84000580600590e8809084c1c3901022100c207005c0100730de2f9bc44005c90dc9d34004501e187f40787dbe480005f3fb9f3e04b00630e820a0645020c071100de0004450416006a0000170392e5e94000694999c703bcef8206cfd4ebb0006202d3ed9b0b81e58479e4beb00074d41e0077120df00b065905ed00008e0003ef010a840cc3b7b94a00161eeee40ea1f28a03faee95b000120000915de7b20aa3fdd2018d8ada2fa3a7e300620003008ad41f008d0c1c00900119300002b40200900406ee0d009200021b02009300001dcfaac93cc4e05de7b209c8ca8c018d8adc6e9bf502a4c9f309f5008c0390b1fb3cc4e0039eaeb2b00300960f0097041e0098110822098e05060202041f009a030159eabf943100bb0897d2e64e00990696d0340078d299f874b2c504cfa5d8a401009e0f08009f0dee123f00a00c1513230411024c0418044c0fa4c68d74b2c553a7c30c8dcce2e500228feca374b2c56400aa0af9d98202a4c9f103ee99ae029cf6fd01f0009ee00193a1aa52007c8eded805a2cd9c7000b6d61e00b73ab0838c4400bd041500be0de8133400c112032502a40001a1000603c204082f00c900001653a7c33000c9000026038d9ee3430103cfe68a3100c803d5c1993cc4e205ebcbee06fbb89100f000de028eded803e3c0f03cc4e01eeee463d8e802fa0e00d80f00dcd4100200dc060ddc174f01d91a0502021155001e000f6c05040d570f02b411a1f8cd4000f183c2d407af8b6001fdfa05bda5440025a6d0a209f0d98805acabb1b0012242828533035b9dd0a84dea9d6500e6028cd6d874b2c57001016a91953000e001918bf93cc4e002868aa0b00d00f30f0a00f60f0caf0a020dce1b0861065606032e0ee10015c5010a04e0061f010103023bcad0ea310127ab8fd03e010208012703e5c8f001f3b8d28e01010183af9b4800b681949934010702ed92c44314010d010035d0c1d66f0114061e05c50dce1e36025904122e03a5000d8b0708210f011d040a02128980f17f0016929edb06e0b29a7000260382a6f94307fc08e3fece43016505bc9e9948045709012504d5beee40015d04014003a6bce940011401b6c884199e86188ba574b2c302b9f7a001fbb4c053a7c41eb6c00cf31c0137011f10013c04140db6225f02a7041a02024e13410d10045e0f0a4a00014b0000170006e800014a00034b92bff33400260006d8000149000025a012002507b3bfb740002501fcdec34304e1a6d0a260eb90610196b198be059dde8774016a09001dfc03a0ffc401e296ba93016a43a8a01dec9502cb9cdda3014d95d7de311e015c011f1601610a0402020db627068f0b06a316032f01660b101627021009137e0f010c0e139999eb5c09e286a0d804e990fc7000252396a76f88b364017404efaaf04001b803037b0409a60b017360eb903003037b0495d8d64f01970782b7ac4a019626af8a188ba502cb9cdb0188fffa02c8bdbc04e3dc9107f701880494f98c431c018e0f018f318c89b0470901980f018f0db42c064b0b0350161f14ce1311035d6b1919019f0f02f3a9ed873301ad86a0d830019e00002601e5b5cd4301bb9c828830019e0000258213002504e5d6e5400025000cab05bf8fd645019d0005ed0c0191d3b9b034002500002f8812002f058b968e4005bf2ce7e73805c08cdf83300201b904eed49801929ed94dea9dbf019c6cc5c9300380abecb81ccf8d92702901ab0f01af12141901ae0f01bc0d9c333105fb00000101110a3f0a0007020600037f1b01c80f0ccb0601d00296d8dc4001df01b5eaac4e01ba0601df06ba88c402d8d5b38e0301e605e6f1d24f002700063109cb93e24801e804bdbad2470168048cdf83400403fc06c5beb04f01e7f0889e1bfda76001c2c2ea2801920395edda442801d80f01db2cd4e9c8451801e4081f04069a36261d04060f0d300b1800010f016d0e086c04b6b2f74006aa0032e5d00698e5cc820025000b5001ae82d427e1fb0496faf601e099ca00fe060fcf0f044a0592bda84a0449070e021509d8aca04f02460003eb0301cc000215d11602158007848da04dea9b01929edbce08bb83c2d430019f0eccf83038020b011f2d02120802060206020d803f9f0219002104571a0000010d020e0b02020805cf340a99121f022aeb11011301daf43106ed01dcc8f24e00250598fc9c2ccca4700304ae05c0de984f023405a78fda4a026206afe6cc46020503020d8f0881c2884f04b3d7190234ad1a02340ad5f23b063f01f0889e02e9979702e6a9cf199e860380a19802939ec508f0022f04c2c0be02cff5b56f88b304a486c000f444022e28dc98d04f3202390d80460204066f023e1514000a0411000c0413180b2f0a020205065f2d04a00f01a2081e00eee2f52000eec1140935039a90b3450204c2f4ab9a3f049a06ce83f04804c8070e024e09cdf5864f04c6ab18090b5b0f022c00027f03e1a2bf430f024f0f0229199e886d82d26006d1f2cb883508fab2b0d220878c000005c5e380c049023f2586c6b002060a7f310247041f0008080ce64e40000a160202021551000a041c201f04870f063b130202124008f90a100156a916370a670e02043f00e8cb14024ca31805aa0003f3a1f756027605f2d3da01fea8bf88024abf120b0705e781dc4a027a070030000a0b0607aa85a84f06f0991a06f005024902ea88e001ffa1ab8e026e0406939aad8438021900024202818ba261bcd07980d4199e8602f200f506b60589f0d64248023d8e1f024502000a0236023f0412020cce536f0001032a01f00f04860708b601a701a842013ca5140001033001980e1f06b80104dfc1ab5400e8021500d9931003520300b6219f9273a3a84096d9910f024d8b9a8a3f06c19f1a024d03a194a84e021c4096d930859e6017024cc7e6a03f01f130abe25396f24096d9199e8601e09700f3024002d783f4019bfed885002e04dfc1b84546023321fbbba24f000a0602242f0235041f01f50ccc5533023d0101e71c132d02310c02020005066f005c01a301a40001a1763301900a04dfc1b35f0010c4b89b38022ad51b01090000be279fc1340472cd002a05022c03ae98e24f002e0304740e022c7accb03e002d0004760905022e03dbaeea6f88b17f02000183cd9d40021401e0d4bc04dfc1b68405b704c4b8a8474202211f83f8de185f02c70336022c02020cb454146f22000d0f01f71c0204011557001d081404aa9b019c36011799123001830404c4b8a15f00010300c7dd140214e51b00f0011000c7d1e9023504440808021a028ae5aa4f002f0004430a06021904ebc7e45396f404b889a474a59f27e1fb4096d905ff06021b03d7cfd00186a0d86f88b30181b3bc04c4b8a604ff0378000004b79fea663c020adc1f02130612390001020e06020c9c52168f20000d1c0202174f00271a00010f45005104000c95019631020c93152c016e1404b79fe3000001029f00bdef1701f90103d5d28b006700bd8ad95195fc59022a01a9e3a101a4d182800901fe05879590029fc9f28f01da02c9a74096d9600b01fb08cd89a24096d701ffa1ad01a9b78009ea8403ff0201fb03c3e4846ceb9204b79fe8bf0010f8d0fa393801eb1c95f7820e5f37000102040c984e5f2e01a90c00090208000502029f0056018d018e40006d8b1529015a0c03f8d0f55f00d80000af97170010011400af8afb0231009f010002c4dcbd01a4d184a5005000002ba9a2c603fc9bc1018fafcf0001c5b0cc01c5b0cd005195fa018bb2f807cb87fc4096d714f0003002c8ce9b47002f049a859c02ec82c727e1fb029fc9f001f9faae03d7e28e09ea8602fa9a9b6f88b302ebd6a604cbd401ea81a15396f25cca8001f8aaf403f8d0f80000002ef3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462340001020a0bfe4b5f++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20eb6010200020205a1cbce018ffbc009f80018040203f080a86a001d04001e1a0e9c02040000020490002139fbce310026040027080e9c030652002803b684da01aaa2878314002701e49dd602c1c6e68f0027020000000202020266eeac01a4f4a603ac94a507d1f8e21ccf8d92000044ffd6e01202060e9c0418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20eb601df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q3 : Segment.Describes 6 13 1330644130 1417710524 0 (result 6 13 plan6q3).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q3 : Segment.Describes 71 13 1330644130 1417710524 0 (result 71 13 plan71q3).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value3 : ones 6697415 (unionWord (result 6 13 plan6q3).2 (result 71 13 plan71q3).2)=6675041 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual3 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+3))+87))).card=6675041 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=3) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q3 good71q3 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value3
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q4:List Round:=FullCountInput.inputs.zip (unpackRounds 32 196 0x208020204504100e70a96943f00f3b8002316430de4883400e70ecdb637008713a4ac38a000e706af2f11e30a96b232001d0bc2dc350e590de4903700870ecdbc38a002b505c22f09040106b03111dc0a96d63602b50bc2e437016f0de49638a002b5058fe63f00a905c2c03100e706b02511d40a96dc3802b50bc2ec38a002b504b3803f00090590843100e7c2e4261634b0bc2802b50a96e438a004830488be3f00e7b39e2201ce0590a835081605c22708f806b0c239a10c7fbada2f00a90488dc31048204b3c23500e70590270b9905c2f439a001ce02b9c83f0d5abaf8220d5989802600e7b3ca2801ce0590b638a0039b01ed823f000902b9e6310d52bb9c260d518986280e30b3d229a001ce01c2b43f00f001ed21055e02ba8a360e37bba42801cd04898e38a00479018dca3f00a901c2d2310c64edc42600f59219008803bbaa38a004747ece2f0c608de6220e1501c2f6350a9d01edcc37047102ba9838a000e564a22f00087eea21000d0100f28a1200e4c2fe2800e4ed19a1054f44d82f00b064c021046d7f8e25054f018e923700e3c38629a0046b3c842f000844f621054d64e42503897f9627046b018e9a38a002a626ee2f00083ca02100e2459a2500f0ec1800877f9e28a0054c17e42f0388278c21046a3c15063845a228054b64f2289f00e20110be3f00e2188221001b27b02508bf3cce27008645a828a002a60dc02f07e610da2100e218a62501c427b827024a3cd428a000e208de2f00ae0dde21039110fc2507bf0118ae3600e227c028a0038503fc2f000808fc2101c30e8200014506dd118425038318b6284800e2081f0d053e0f2400e202f22f00e1049a21038109a02500ef8a180087118c28a000e1601f000803902100e004be2500eea81800e00e9028a001c00f00077e1200e003b42500e004c62701bf09ae284800e00a1f00c30800b3041b012c02181b00e01d1f00071e11004d01002e01a22003ff03ba003702810104ce367300df0f1800010200413f0007011100df421500ecaa180360c2194800de1c112f00dc02152300dc02172400b10c130261531b1600010200493f00d8231101a701002433000c4a17008701b0020054581800d5101f1700d32c1f000918111300ce494a00474f100001021f00122b1100250210013b2c1c007a500228000738111100bf0f000904111100ba2a140202155f000a04021c3000b70000940a1300b8351e0045331106000102312f0082090025009c0816006e32023638000b14150700920c1f000a03001e0006008825062f006c17021a35008e070001001b2a004b0d1a00200211000a020024000b1002123400010000090c130058121a00060411000102004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 213 0x204040202503507b30f00fa06d4cf9b4e0064ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af00fa8fe7b93f0064dbc52205c8020109ca1300faf7c2ba3800fa038b8b8c48af00fab59a8f3f0064a0ac2206a6020109b41300faee81d23800faf7c2c239ad00fa8e07bc9ccb5f00fafafa221353021101099413004c02010abc1400faee81da395000fa02082f3602df0f00fa8c07c9e8ef5e01af01f3f7de4100fafafac03602da02010a9c1402da02dbc5c4485000fa04042f1802d156532f1600010f003f8e07dd91d15100f4e6abba3200f4f3f882360104c81a009102a0ada4020009b0948d09b094e2e81800ed060a2f1700ec2d1f4702c4ccedf03f00ecd382da3200ece6abde36114501f3f88a4702c4faface399e07560f00f501049a01ccee8e42092201d382fe45066b0200fce414075201f3f89248a101d8aad6d43f00ecbb97d43200eccceeb23600fc861a01d8e6abec39a001d8019ba4e44f00ecaad6f03200ecbb97fa360010cceeba3801d7d3838c399e02c10f00f4b21100eb9ba5803200ebaad7963600fb821a02becceec039a000eb7fd3c43f000a0000f7ce1000ea9ba5a63600fa9e1a00eabb988839a0065773a7b83f04897fd3e23105700400f80006420000f9ae17065501aad7a448a000e96bcbd83f0e7373a7d631001e7fd4863501860200f8fdfc2300e89ba5b439a0039d67f0e83f00166bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f000967f18431000d0100f5981200e773a8823700e77fd49638a000e74dc5ea3f00b260e0a231082c67f1a8350ca26bcca03700e773a88a38a007383dad2f00e7014dc68841056a60e0c635065167f1b03707386bcca838a002b53af68e3f00093dad2100e74dc6ac3600f6ce19008867f1b838a000e736a3f43f00093af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488aa3f000936a4903100e73af6d035000e3dadd83701ce4dc6ba38a002b529feae3f00093488c63100e736a4b63500f6d81900883dad28a100e72894da3f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b52385a03f00092894f83100e729fef035000e3488f43702b536a4c438a002b51eb62f00e72385be3200e728959c35048329fef837016f3488fa389e04830f00efc81000091eb6e63102b52385e2350028021100f6a213048329ff8038a001ce17e28a3f00091bcee43100e71eb72500e72385ea3801ce2895aa389f01ce0014aaf84f00f017e2a83102c201001bcf8a5300f6921900882385f0384800e71c112f00e702152300e702172400ba03008e02102200e70f00efdc10019914ab96310050011100f5cc11000e1bcf92370001001eb7374900e7081f00091802021541000a04021c0202176000ba0a14006000181b00e70eccee3f00e713a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c800010002000ecd8abf0035021000f50200d3021200f6c21300e717e2dc384700e7020a2f00ca0800ba041b0001000102004618000102010bc29c5f00080de3e431004b0ecdae35002900000b13a4a433003800002e0114abca0200547300073811000b141500010000090c00000143000100020002105400090411000a0613000804130001021a002c4d++unpackRounds 32 304 0x60204160f0202020408a00906e14498e78d4f00380000a219f3b3aa4000200000b6a81700a226cfdbfa09baa3a20dfdcde701aaa2870c89b9d20fb5cdf509f000760000a20bdafdbc069fff90801d00a2081f06340a0005020454088e0100a5081e00a804ece9c810ddc3c88400a80400c8dc1300c81db9ec984000a810cce4954000a815fca7a9440070e49dd601dafee313d5fbb0b10800b41e1f00b74e13060204160f7e0020100401090c09027000bb02020380064adfc0c15f00380000c014b2a9aa4000200000d4dc1700c022a5e89a0c89b9d014a1c9f7c0001c12d093861793bdc98000d4a508a1af9a10d592dc9301b80000c4058888d2400a00cc011f00cf020802063e16067e02b816041302120d6400ae0001cd0605c6040404024d8cc9f58d0038019883e64000db0001e295acdf3500f600002c19b285b212d093841ae8a3abc000d2ba19c0c6fd5301e9ac94a53100dd17e7d3d004c3aac58000b203ac94a306f78d92089890a7c00400ec0f00ed011700f1041a00f2061303f73419083003f814112603e10104043b180a040a52c1eeed4f020daaaef00bbec6c2700023000219f91601130e9fdaa84000f019eecfaf4400f003c9d6c979d3fb07e696e4b4011bd5a8c63100c9019ccd954000aa02b2c0a779d3fb7400fc0000f0d5a6bc08d6959c61cee2ccb10f00f00c122f0800f004341e3f01f116020202135400d00c04010306511101f9081f00f709d298e04100460ae7b3c179d3f974014c15bdb7a040002714fd9cb81db7c6c5800023901301060300ef00001f098cb1b040010a04f1b2f74001fb03c9d6c779d3fb0593a99c01a4f4a601adf9a203a1c9fb0c9f8cb20cf41100fa0f0a00fd341e2f046712040d020c090a0708000506ce01050b0228081e010a04b6f78443011302000fdbcfda65002717ddbb9422c4eed5800023ec09fedb87520023cf80c431001f0fd38ae4400118079ebcab4000eea9f52400f20100d707ebcdda06bba1b20ef5cbbf139c82822cc2ce02fa9ae208f00a01080f0109011703010d041f010e12061a2145047d1a1e047300000f0a131501170f00c500011cfab2a433011ce78bae32014f05011c08aaa5b64000220da3a6bc40016203a9b8a34708013410ec9dda79d3fb06cf80c604da8dc74edcb303ff011608d0dcba01b0aec4801401290f12012e06040602041a267f0b013302002f180257041f05630385ffde4b00fc000148ce1001480216014ad019014af314014a05c1f5ec41014e118dbaba01e6cae007989a8e4999c700fd012e03a6ddaf0a98d78e0590f1e905d6c1d779d3fb0cf8f5ea06d5a2e30893faf610f01201200f1201210f01191a2b2d18042c0f190124041f042e02b2d89a4101240cb694884101370201260139f2120139b114018000013ed8000b80bff40b80bff10002e8afcc01d1d2d10793c8bc06c0d8a701e9cd8d000892ada40892ada50e85fac81df91f01140f1901152c1f4d0210fcffe23f0116e2ecc4000383d1940383d193c203fc01011fac0004d3b79e04d3b79da0011ac6fa0005ede3b005ede3af000077ee9677ee9504f609aa85dbc20685dbc10de78be0b0af04dfaf952f02ec0bad948e4200fae2ec2606e200010ab41702ec0daac78048ae02ec0195f7be4f00f9dfa92202eb030108b21208c70be2ecf047018b0cb694ba48ae0da91cf6ea3f000a0ac68b310f9e0301080202ec030109b81403e60be2ecf848af0daadec42f00f9cd8b943203e70401088e1000f9dfaa280dab0bad94c049ae03e769a9ef3f000a09b5f2310abe030109b812010a961a00920adfaaa248ae01f401bcc03f05dc08c6eabc4200fa020109020abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f000a07f3d3ca4102ee020109e01208ca02010a9a1404e209cd8bc848ae01f402b0a3874f000a000107cc1000faf3d32605dc00010ae81701f409b5f338af0abe02e6a4834f00fafff1a43203e8040109f210010a0a05dc08c6eaee49ae03e80388f3df4f00fac9f0a83201f4fff1c8360010cbf1fa3803e807f3d3fc48ae01f403bae9a14f00fa06a7a0cc410213cc1800fafff1d038018b07cbf28048ae08ca03eab1e14f01f4f5ab8a3202ee020109f01207d002010ad21404e206fff1d848af01f4a6a48d3f000a000107c81000faf5abae36010af81a009206c9f0da48af01f4d0d3a93f000a00031a9e1003e8040109ee1000faf5abb63801f406a7a0fe48ae04e204ebdcbb4f00fadfc1823200fa020109c212010af61a009205f5abbc48ae01f404f8f4f94f00fac4b7f03200fadfc1a63600fa0589f0ca4701f405c5e2fc48ad03e88c05b7c3e75f000a04b79fb24101f4020109941200310211010aac1403e80589f0d248ad00fa8e05dac2c15f00faf8d0c232005a0001220109d610010a9c1a00fadfc1b4395100fa18112f00fa02152300fa02172400cc03009f02102800fa8c06a589d15f000a03d5d1ea41005a01110109e6120010b79fde3800010004c4b8a2575000fa04042f00091802021541000a04021c0202176000cc0a14006900182100fab8d29b000100027f0107d81000010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0202083f00dc0800cc041b000100010200461900010f003f8e06c29385510064f7c28e000152000e038b8afc43003200000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f300073811000b141500010000090c00000143000100020002060a6400090411000a0613000804130001021a002d4d++unpackRounds 32 131 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a61202018a030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f010e0100c9048afbc80ff7ffc48404002b061f038f0412002da7fdbf15aaf8cc1eb5ab82b1003095b41202060184040402a703080412007101003f15fde1fa1ea2a3be1387c4b000380900390e760506020260003c0614003e1990b3be1cb7cfba84003e03f8c2b6400046521a0048761104c601009504004a040056e5cf862fe2b3f201fae6ed01cfde99058db8af0ad5d98008f107004a0f009c040380022c86deff53005800004c2bcdfec2058db8b105d7a8da09a1eddf01f000500d00510c13005208060204025000520e006209fa84b640005209a1ede105a6848804dc93df0191ceda0eea8eb005f00900520f026d0000a536ba9bb94a005e0000522abcafea0c88cebd0191ced8029f82ac01d5928105f01600520f01620500540ce0e5921ce4ecba840054018584c944005411d0ef8c4000580d005970092500b406005a079dd1ac22a880a08e005a06c898340042f403b0d18413e3b1ee900e010e061f005a39dea2af4c006600005a23eee6d401d5928304b5d5ce088efee301cef4f405f016005a021f02070b00b605d6eaf81cffbdec85005a0bdaa0d544005a0292c2e11aedac88800b005a081f01ac0100bd0a005c01e1b7e020f4f18484005b0fcfd3ed44005b03d9a99520a9c5d480005f541e00606a0a0602040a000003040102c50062023da9c4a157006e2fecba22a6bcaa01cef4f20880f7c011819f93059a96e608f0006324a59df401aba69e800067361e006812580b060204040a0005060102d6006c040427006f01007f2fecba3000709a96e40ca183fe15a1abd109baa3a407cedcad22b9d6fe02b4c5c705cbb2dc10f1007c38012e007f0a08580c060204120b96000a06100084041b006e41c9d0df4000300000861abb8dfa40001c00009a8517008620d5b930011305caaec541008a00006206f5d4e44002008d011f008f06020602560f6800910800930e006a0000950b94b1e413cbeb8e8400950400b5a81300b519e696bc40009507d685cb4000750395e8fe40006155d5d43008009e0f00a00602084e11080202069c000f0411000100140001024498e78d5e00380683ffe818dc9d8a800020d00fb5cdf501a4f4a801e49dd620a893de09baa3a20ce6b7c701aaa2870c89b9d20aa59bf901a4f4a60395e8fc0481e9fa069fff9061cee2cc0009b0948d09b094e233f300063800000001000000001e1202060ae100080402040202040206024e13b1++unpackRounds 4 4 0x20406b1c78e61cee3f2019e010400040204f386b606f0001c01a614018a0264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a61202018a030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q4:List Round:=FullCountInput.inputs.zip (unpackRounds 32 308 0x1602021702501104c302072f04c20c0b009f0c13a4ab4f03de0ecdb53818f80de48538002c0bc2b70032e5d032e5cf003b98a413a4b002f802f60ecdc2380f00e531e5dc3f1604bb060c0205da2d6f1b00f257582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b11a18cc8adc0ecdc05018e30de49a380c00e3010027cef65f1804ba05c02f160c3e0f00f20d0b0098120de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080e00e30f00bc9eb0163013002d0a1f00f2ac101c02d60f05aa070b0098180bc2e94f00450a96db3804bc050036b31100f2c2bf00010021ccc00bc2eeb900bc081100e31bdbb83f1800f205982f1b0b430f05ab55180a0098180a96e34f1727b0bb2900e3e31a03ca030036830201001b9a8a0a96e8a309880006b0c8470b00e301000016cb806f1505ad0f01e4fe101604ba0f10ac0e0a00980c06b0c14f159c05c2eb01005800e3a71802dc0000369f00020015b6f606b0c6a6000fc2f8290e00e31297ac0a025f1705abd81f4610a105c2f13f0fc70590b13800f2b3c12913370488db000102138fc205c2f6c80e000590bc380d00e3010e8e9c4f1900f2be1f4610930590b53f0dedb3cb2900e388fd290fac03baf90201001187fa0590bac8000fb3d6290b00e30f0c07d2ee20180fa204a42f1603c80f0fa10c0e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e50201000eb1dc04b3d4b10deb048992380a00e30f02d60898d2301800f204922f460f9104898d3f1253bba32900e3891a02c7ed9f0201000bebde048990b90de003bbb0380b00e30f0b0baafc20180f8003f82f1b06800f067f55180a00980a03bba94f0eab02ba9138075901edc33803c60100e3d101000209a5d403bbaea50dd002ba9e380d00e30104e7f44f180f6b03d42f1a0dad0f00f20a0a00980a02ba974f0ccaedcd2900e3f51a057d018de702000106f8c402bab802cd01edd8390b00e201000003d9d80c028f16066d03ba2f4700f0edd32f00f0c2ff2900f0018e89380bd97ee9280bd4bdca01edd650000fc38a290900e0a21f091fb6111900eea61f4700eec3852f00ee018e9338057c7f8f28057c64bd280747b4ea01c38850000f018e9e380c00de01f5c03f1800ec038c2f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280900dc0f0373b096201900e9f21f4605747f9f2f057464eb280574459928090f01003c9f4601b6e5c87fa24003bf64f6280700db0f029173be211803a302d82f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280a00db01004bfc4f18057202c42f1500e90c1f048a57582611057245a72f0a623ccd2808fe271808031883290480c1aa45ac4009123cda280a00db010033c44f180570029e2f1602b90f00e90e0a008f0a3cd33f097c27b92800db0118a3014700cd10d92704b98d903cd840000e27c4280800da9000000022b40e7f13002d1202040202846f4600e827bf2f00e818af2801e0000010fd025601180ddb0001005ecc27c297000e18ba280c00da141f1a01d0f01f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb02010040ba18b8b6057d001192370900da0100000af05f1900e8d61f15055d0f02620101d503039b0e008e10118d3e056d0e892806af099f28039c010004990201002cd21190b601ec000e94370900da01000006a0146f1300e80c1f00e8bc101e00e80f00e455150a008e160e8f3f000e09a72800dabd1900010000e4038d0001001f880e929401eb0009b4370800d9c61f009dda1a201300e70602040201a86f1501cb0e020502065f00e70a0a008d0a09ad3f01cb04c52800d9b3000239002e7d160522a609b230000e04d2280900d90f00a4a808201603850201822c4f180001021f01cb031200e404cb00014f010103bd2602a70100019f005603a51f02010009ca04d08702bc0003c8370800d5010000544f1800e26a1f1500e20a1f00120000eb00002b55150a00890c03c13f01d3a91900d44118000101033905b003c64702ad0001b4370600d30f026a1e10201300e010020402502c147f000d0d00d30600c5100502024702ff0057580055560a00871401af3f00f1491800d2231801ab0100202400010201fc01b28300c556180900d0010c183f1300dd080204023e5f00dd0b0700d00f00d151522700244f100a0084044f2f01632b18000f04014b0600ca2c01020052540073001938170800c7010002064f130001020402121a2c167f000d1c1800c90000260a14003a02013f3738280029351308006e311f008f09002800a70817007732023638000f0000143608009a0c1f00010908008d29062f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 469 0x160202170250000d05260cc5018701884f01d385182501430803d5d29d026f00a0851a0b460500a0b10222028596cad33803aa030e0e0408c790da4f01f402ebd6a6430e01c501a593be4f082b86a0d85396f25cca822087a203d5d2a001f00010038b8b90483001b501179a84965f0db70923098706020a0be6476f2e00010f0c9c83018430083e811822013202038b8b8b5f01b9f7c2b93901b9ee81c93901b9b0868203fc9bbf79110d8305d599d44f0601b9f01f01b99919018af3ffbc6f88b37bb1a0038b8b8ed00010f7c2c6392c01a3d21f3301ae18020bca445f2901690800050202027f01809f00d47d172001181802f7c2c15f01a7ee81d13901a7dbc5b3024900ae02eb9ea24701a7040d10be05facca84f0701a70f018202c9a74096d96001a104f097ec02f7c2c4830010ee81de39290191159f89c41a5f2c0001020bca424f21015c120f2f0f3200019a797a2200cc77171e011b1202ee81d95f0197dbc5bb3908ea02008993150179000390d0f6571501970681cee602c8ce9b8f0193049a859c02ec82c783018ff201b79aac02fa9a9b92016eeccdbc02ee81dc700010dbc5c83927017b13ab913f1b03050f15c70bb0403e00010a1c1a1277782f00bd75171b01091002dbc5c35f05eb06007d9b11008e060173bf11018397d3b43905fe0d0fd9020183c6ccee3e0183d627e1fb029fc9f001c2ffefc602d9e4f7d002dbc5c670041f02a0ada8481d016e0f015211c4e5c04325017d0f04a80b963d3021046f12020b3f0ad6777800754b1a01021002a0ada35f09a4070078c71005be030078810024177403a59fd847030f0908017303d9f5d04f02fc03017801dcb59a02a0ada68910ba01fafad44823016f0ff1e2b01a5f2101800f00780afc3c322104490f08f80b100596757625003873111a01050e01fafacd5f00abf3f88939016ddd1b14f501007b82d7250452080c017005abc8b84f01845cca806f88b363016d02cfefcc01fafad2830010f3f8963921016601000ea4f3ee067f2205710f190d0ae23c3121053406002f159604016d6b161900fc0601f3f88f5f0a45030074e714018200016cd382f9350338007bd89347016cb31e02b604069206b1819423888c01ea81a15396f201ae82d427e1fb36d5bc01f3f8940dfa0eec0001e6abf2571d014e0f00d80ce9dbe24121015a0c1f127a020ac83b4002ab0a13029e081f08dc6d6e211c015512020c01e6abeb7f016c0000668517032acceead0149052d6a81dd370402ba0f014a04fac8e25396f273d5a801e6abf0ee0eb201d38390481c0145a8000bbf84ba0e7f20015512020ab4375f02a20a1410b60f10bc006b291600e51001d3838b5f0065b91b014397f92a0c2e002cdfe0470170b102a9a2c603fc9bc19206014404d795825396f228cef001d3838eef02370822013f0aa3df82145f20014d0c020aa0375f1403c41a1f014e04107306014765151400df1601cceebf5f02970600618111028b02006195150c0100000bf5af5603c40e014002a9a2c815d6f02ce0d801cceec4ee0e5101bb988e481d0133099fe0fc4f000108170e1c90362f21013c0f027d03013c031200d21a01bb98875f0010aad79d39012ca31b113141b2fc3803b4080130f91e01300585929c01bb988c81062b01aad7aa4818012c099fe03f110e021b013709fa343f160981021f01390a00676845003565161200d11a01aad7a35f015a9ba5ad39012bf31b10f95cf58e38015408028400012cce17012c03f8b8b001aad7a884061d019ba5b8480c012b0f011d08a08ce6470848011b013609e02f15013a1c02153f086c060057676865371200d01a019ba5b35f0fcf0183fdfb48005d04012a851206fc01ef80f648028002083bfa1e0130ae40ee8e019ba5b6870ebe0183fe88480b01280f010b07ace4da47140833021f010f09c634370c04c10f05e61317001701082f0001360a1200cd180183fe815f0f967fd48d38108773a7f93810876bcbf33806070b01f9fab06f88b37f012802d396b00183fe8680000f7fd49a3816012106c198b0045f1e00350409ac344f53012e7fd4933f012e73a88138012e6bcc9738003d00011f0601025cfc1f012e028188ea7fd49879000f73a88e3815011f05d9a6f44f1f012e09922f012e03220f2965662f0129001100c61873a8874f012e6bcc9f380f2367f128025a00011fa3170d270001012e0f0255e295aa73a88c66000f6bccac3815011f04f8c69c4f20012ef8332f1a05930a072f06d903012a61161100c6166bcca54f0df567f1b1380ef060e0c53806dd0000558716012c018af1fa01d2f8fb8c05b1bcb3da6bccaa660afb67f1be38130118010004aaffe06f1a0126041f0caa08de3330140370161f0125060250030125031000bf1667f1b74f025c020050cd0102340050a91808c7003dadad47025807011e8e959267f1bc6e06c160e0da380b01170f011903edd1fe450401001a012308c42f15012618022f01250814012f00003261151000c01660e03f0ab5000051b3170117cf1a08a60001a1d2c457025a07011ad5b58c60e0d86e06a8004dc6be470b01160f011703b2db9c10551702520f0125aa1315024d1a02113f002804003563640061461000bf184dc6b94f01963dadd73801160a047b02100040598bc03404680105012024d8a44dc6bc6f0689003dade44714011902fcb6d4185f14048a0f006492322615066202020d020e0b0c098f03465f6025023b011000c2123daddd4f024a040053d712023f000053b3160038010053c5150132040237018bb2f801a9e3a101a4d1824886ff00f0011201e2d1b43dade2700662003af6e44712010c010002c8add8067f1a000102080207f6326f140117121f02210a0708310226010325050e00b5103af6dd4f000f36a4bd38004ae91a002e050106cd110329c5b0cc01c5b0cd01cfa2d63af6e2eb04060036a4c8470b00fd0f06df9eaed60c441602150f002f07dc30311605240f0523005d2d0e00aa1036a4c34f0041f31a00fbef002a0521679ad837021d02010a0189dbd236a4c67302dc080e00fa0f00ae01f699a8145214051b0f0109c22f230c03190f02150b022702140000725d5e00005b540d00a9183488f9005f042629fef73700360200fa9b1400010001066caa92340113000020010376bcfe3488fe63000f29ff84381100fd01d393b402026f19051107b02f3f18051106032f031002010759150d00ac0e29fefd005f050c2895a3370501020043e1140315000043b6e525010a5cca80018fafcf020193d0ea29ff820001f302242895b0371000f70101b4dc9a5f1801050a0202078e2f6f140205100202090202087f020b030104030c00a60e2895a94f02052385e93800f5871a002300021bcee7560307a932e5cd000185a1842895aec2041d2385f6380e00f2010001998cfe087f1703030c0206f44f15020112092f002801010a00003059150c00a30e2385ef4f011600003c9116003d021bcf89005702f01b83a6370303001001fe23d8bc2385f46004171eb79c380b00f20f00e90181aaa010511402020c1f005d06da2e1440000d0d00f30600e50702a50300315b5c59370c00a2101eb7974f03171bcf913800f1cb1a001e020124003c95100100fc1eb0a933aebe1eb79aa102db011bcf9e470e00f101006cfed4166f1301000a1f0100c22e163206000d1c0202174f001e0e0207020805067500ff0a0c00a2161bcf974f003d0214003cd31100110100efb91500210200efa3f90001005195fa1eb0a7289bd21bcf9c02f3000f17e2e0380f00ee0159daa4045f15002f0402020406b02e7f4700fb17e2d93f00fb14abc138004f0100ec9d1500230000ec8b0032e5d25600fb4dffc617e2de60000f14abce380b00ec0f00964b8ce4301900fb068e2d3f190001021f004e595a00000057640b009f0e14abc74f003f0214003ba51100400211003bad140001000de3e30032e5d032e5cf0044818214abcc03f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac414000102060c0205f42d7f++unpackRounds 32 448 0x60000000202020266eeac01a4f4a600f0050028021f002804c3aac508e98f828b0028061c00c405dfeb8707ebcdda830700280f005c02002a0a98d78e089890a70cbdf4b001a544ffd63300300e9e20029500015f0612003502fa9ae20c829af43bd9f0b3003b06003d0e92053405d9030273088cf4bb43004c0fcb928a4edcb379d3fba200460a00470c150048070620022803009c02004a0200114edcb330004a79d3fb4edcb3600048028420051508004f06020e8a085801da0001e20aed93974999c77a00510de4c7aa03a9b8a301e6cae005c2eb4999c703f00f00520f022004005409006b09ae84ac44005401dbe78d43003d04b3eec84000580600590e8a09084c04b00004b30a005c0100730de2f9bc44005c90dc9d34004501e187f40787dbe480005f3fb9f3e04b00630e840a0602040c75152e0410020e060427006a0000170392e5e94000694999c703bcef8206cfd4ebb0006202d3ed9b0b81e58479e4beb00074d41e0077120df20b0602041489024a040420007d0700f60cc3b7b94300161eeee40ea1f28a03faee95b00091f51200125de7b20aa3fdd270007f2fa3a73000620003008ad41f008d0c1c00900e1101c80500900406ec0d009200021a02009300001dcfaac93cc4e05de7b209c8ca8c018d8ada6e9bf305f5008cae0390b1fb3cc4e0039eaeb2c30300960f0097041e0098111202d70518b90501410e009a0000af09eabf944300bb0897d2e64e00990696d0340078d299f874b2c504cfa5d8a402009e0f07009f0df0123f01600e15006e00132200100003540fa4c68d74b2c553a7c30c8dcce2ef00228feca374b2c56400aa0af9d98202a4c9f303ee99b0029cf6fd03d5c1993cc4e00193a1aa0cf0007c8eded805a2cd9c700800b53ab0838c4f00bc0dea133e03ae1002020d450673060300c5081f00c800001653a7c33000c8000022038d9ee3430101cfe68a069b97ee3cc4e005ebcbf006fbb89103f100e0028eded835d6c603adeaaa3cc4e01eeee463d8e805fa0e00d70f01d0d4100200db060dde174f01d70513c20001ce0c1002a40504044f0f01aa11a1f8cd4000f083c2d407af8bce70037c07002100032bc4add630012106033e029dd0a84dea9d7400e535d6c601d780927000fda06a91954200b601918bfb3cc4e202868aa0b01200f2011f0700f504020a020dd01b088f0655021e132b0015d0020a0680061f0100030239cad0ea31012201dff2f24d010104012503e5c8f0058ff2f104b88ee6ce00ff0183af9b4400b981949934010542828503af94ca7314010c010035d0c1d66f0401130f05670dce1e32025b02120204010b020c0000090a0708ee0f011c0a04128980f16f0016929edb06e0b29a7000220382a6f94307f90698e1f043016708045b090125000143a2adb6300143c403a6bce95302adb6c884199e86188ba574b2c502b9f7a202d7e3b504d397f653a7c41eb6c00ff41c013a011f11013f140db8224f02aa021a023e134d08140611081f026401014e000017929edb31014d0000230492bff34300230006d604a1c0d2400027c007b3bfb753002701fcdec34304e5a6d0a231014b049fdff640002d04b198be059dde878001016afa03a0ffc605bc9e9906d0cab6df016943a89e1dec9360014cfa05bda54322015c011f1501610a1f01700db42706400b069e121f01660b0c000902500a06b90f010c0e139999eb5d09de86a0d804e990fc7010a26f88b33701740289819e4001b70709a60b017200019187a0c231037c0495d8d64e019504b88b824d019526af8a188ba502cb9cdd0188fffc02c8bdbc04e3dc9107f3018a01f9e488029b9584831c018c0f018d318c89b0470801960f018d0db42c064c0b034e181f14da13022012c4006b281a019e0f02f116a9ed87539661116f01019c000632e5b5cd3401b59c828849b781600025c004e5d6e5530025030cb105bf8fd642019c02eea8e64005eca602d3b9b05e002500002f9a1601c2059f93a64001c22ce7e76f88b3640176000501bc04ec91ae4f038700019c9e6cc5c942037dabecb81ccf8d92702801ab011f01af12141901ae061f000d0d9e3302020860001002110a410a002f03af03101200010f0144101e01d00296d8dc4001db01c4afef4e01ba0301dd06ba88c407c69fc701f3aff8cd01e305e6f1d24e002700063304a49ab84c018bbdbad2340168048cdf83400903fc82fdf23f01e4f088a01bfda76001bbc2ea28018b0395edda442801d50f01a92cd4e9c8451801e10f0f0f0d9c36361d04060f0d3b0a1a01f10f016a04000104b6b2f77e0fc00032e5d0039ecb7211a2000b5901ae82d427e1fb0496faf64096d959e9f702fb020fdf0f044d8eb9883e047e070e021704b1b2f64f01e7030189f088a03002188616020218c1cce24dea9d01929e9f08c183c2d431019d0eccf83039020e011f2b02150f000206020d823f0204188122045d1a0003020d100d02020a07020600ef320474121f022deb11011603fac0cd4106f301dcc8f24a00250598fc9c400045dbeb9d3004b205c0de984e023602c085884e002f06afe6cc43048600023602030d9e07b098e64f04b588180237801b023707aa85a801f0889e02e99797cb0253199e880380a19802939ec5b0023104c2c0be02cff5b58401d401b8b09a4344023128dc98d04f32023c0d8046020404027f02411513000a0410000c0413190b3f0c02053f02a20304202904a20f01a5081e00f1e2f52000f1c11409400000f1811404c6f4ab9a3d049e029cd0dc4c04cc070e025004bfcaca4f04cb8219094f0602510e022d00027e04002c000e024e03c3bdc06d82d47f046f01f2cb8844090cb2b0d202e6a9d10386b0de000005c5e38002f049023e2586c6b002060a7f300246041f020208020ce64e1160000900003d1502040204021c701f048b0f064313021411400b0d0a110155a91537085f0e02063f00e7cb14024ba31805b20002e7eeff56027705f2d3da01fea8bf84024bcd160b1208b7808a49027c030030030b0b13038b9a8a4f06feb11906fe06024daafe8c01a9b7827e02740006a19aad843801ee00024802818ba203e1a2bf04c2df8e7980d6199e8602f205f506c40589f0d6424a02420f024a010009041137024412020cd0535f0001023201f50a00000007020204010201a701a8ef0141a51400010231019d0e1f06c6011300deab1000ee021500de9310035b03025194c2ba4096d9620e0252038187f264f69b7f06cbf41a025203a194a84b022100025102bb978643180251d2f8883f01f330abe25396f24096d9199e8601e09700f0024502d783f44501fb049698f440002e04dfc1b84546023721fbbba24f000a03046e002d0239041f01f90ccc553402410101eb1c132d02350e0200050603047f012fa301a40001a1663301940804dfc1b35f0010c4b89b38022ed51b010d0000c20196a7f544025d021806750602314596803e00300004790b0602320385de984f002e00047904b889a44605023305e6c0d202ebd6a80183cd9dcf02182396a70283eae404dfc1b6b405ba04c4b8a8474202261f83f8de185f031d0235022d0e0202040cb254148f21000d021f01fc1c0603021557001d081404ad9b019c36011c99123001880604c4b8a15f00010300ccdd140219e51b00f5011000ccd1e901c5b0ce6504440808021d03edabec049a859e8f04430b06021807a8dff804b889a674a59f27e1fb4096d901ffa1ad06ff06021905c1d0f20186a0d86f88b30181b3bc04c4b8a604ff0376000004b79fea663c0208dc1f02110612390001020c06020c9e52168f20000d1c0202174f00271a03020f45001a0612000c95019632020a93152c016c1404b79fe3000001029f00bbef1701f70103d5d28b006700cbb9f4df018bb2fa78022701a4d18240024c000601fb07a6df804f01da02c9a74096d9600030000a01fc0f01d701ffa1ab40021b09ea8402fa9a9b7001fc03c3e48427e1fb0194cd8e04b79fe800fd0010f8d0fa393801eb1c95f7820e5f3600010204020c984e6f2e01a90c090208000502028f0057018d018e41006d8b1529015a0c03f8d0f55f00d80000af97170010011400af8afb0231009f010001a08bbb01f9fab0a5002ca9a2c603fc9bc1018fafcf0001c5b0cc01c5b0cd005195fa018bb2f801a9e3a108b4d4c415f0003002c8ce9b47002f049a859c02ec82c727e1fb029fc9f001f9faae02c9a703e495ba02fa9a996f88b302ebd6a604cbd401ea81a15396f25cca8001a9b7804ef3f403f8d0f800000031f3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462330001020a020bfe4b6f++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20eb8010200020205a1cbce018ffbc009f80018040203f080a86a001d04001e1a0e9e02040000020490002139fbce310026040027080e9e030652002803b684da01aaa2878314002701e49dd602c1c6e68f0027020000000202020266eeac01a4f4a603ac94a507d1f8e21ccf8d92000044ffd6e01202060e9e0418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20eb801df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q4 : Segment.Describes 6 13 1330644130 1417710524 1 (result 6 13 plan6q4).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q4 : Segment.Describes 71 13 1330644130 1417710524 1 (result 71 13 plan71q4).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value4 : ones 6697415 (unionWord (result 6 13 plan6q4).2 (result 71 13 plan71q4).2)=6628461 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual4 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+4))+87))).card=6628461 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=4) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q4 good71q4 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value4
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q5:List Round:=FullCountInput.inputs.zip (unpackRounds 32 198 0x21a110204504100e70a96943f00f3b813081f0de4883512c8cdb628008713a4ac38a000e706aff23f00f3b213001d0bc2dc3502b50de4903700870ecdbc38a002b505c2a23f00f3901301ebd61702b50bc2e437016f0de49638a002b5058f2f073f05c2c03201eb0711d40a96dc3802b50bc2ec38a002b504b3803f00f3841300e7c2e426048306b0bc3702b50a96e438a004830488be3f00ef04b39e3101eba817081605c22708f806b0c239a10c7fbada2f01980488dc31048204b3c23500e70590270b9905c2f439a001ce02b9c83f0f32f8130d5989802600e7b3ca2801ce0590b638a0039b01ed2f081102b9e63201eb9c170d518986280e30b3d229a001ce01c2b43f00f303055e02ba8a3600e703bba43701cd04898e38a00479018dca3f00ee01c2d2310189edc426047602ba9237008803bbaa38a004747ed02f02c2018de6310e1501c2f6350a9d01edcc37047102ba9838a000e5641f03ad027eea31000d0100f28a1200e4c2fe2800e4ed19a1054f44d82f038b64c021046d7f8e25054f018e923700e3c38629a0046b3c842f000744f62101e0e41603897f9627046b018e9a38a001c426ee2f00073ca02100e2459a2500e264ec2700877f9e28a0054c17e42f00ed8c12046a3cc62500e245a227054b64f228a000e210bc2f00e2188221001b27b02503883cce27008645a828a002a60dc02f00e210da2100e218a62501c427b827024a3cd428a000e208de2f07030dde21039110fc2507bf0118ae3600e227c028a00385031f000708fc2201de8200013606dd118425038318b6284900e20f0d053e0f2400e202f22f01d99a12038109a025045f0e8a270087118c28a000e1601f0007038e2100e004be2500eea81800e00e90289f01c00f00537c1300e003b42500e004c62701bf09ae284800e0081f00070700b3041c012c02181b00e01d1f00171e1100da01a22503ff03ba003702810104ce367300df0f1800010200413f0006011100df421500ecaa180360c2194700de021a02114f00dc02152200dc02172400b10c1302d6531b1600010200493f00112311004b01002b241000d84a17008701b0020054581800d5101f1700d32c112f00081a101400ce494a473f100001021f00112b11002c0210013b2c1c007a5018006f0138211100bf0f000806111100ba2a1402021502047f00081c1000b70000940a13003602012a35180045331106000102312f0082090025009c081600e332023638000b14150700920c1f000a02001f0007008825062f006c17021a3500010300751d1e28001b1b11004a0d1a00200211000a020024000b1002123400010000090c130058121a00050410000103004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 212 0x204161102503507b30f00fa06d4cf9b4e00faee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af00fa8fe7b93f00fadbc5220fc9020109ca1300faf7c2ba3800fa038b8b8c48af00fab59a8f3f03ada0ac2206a6020109b41300faee81d23800faf7c2c239ad00fa8e07bc9ccb5f00fafafa221353021101099413004c02010abc1400faee81da395000fa02062f3602df0f00fa8c07c9e8ef5e085e01f3f7de41020dc01802da02010a9c1402da02dbc5c4485000fa04162f1802d156532f1600010f003f8e07dd91d15101010403d4010103821402ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060a2f1700ec2d1f4702c4ccedf03f00f9da1401f7de18114501f3f88a4702c4faface399f07560f01eeb81001f48e1401f782fe27066b0200fce414075201f3f89248a101d8aad62f000901bb97d44200eccceeb23600ecd383863801d8e6abec39a001d8019ba43f0f7201aad6f04200ecbb97fa3600eccceeba3801d7d3838c399f02c10f01ebb21000eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f00090183fdce4100ea9ba5a63600fa9e1a00eabb988839a0065773a7b83f00f6d3e22205700300f8f41100e99ba5ae38065501aad7a448a000e96bcbd83f02b873a7d631001e7fd4863504860183fdfc4700e89ba5b439a0039d67f0e83f00596bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e02f000867f18432000d0100f5981200e773a8823700e77fd49638a000e74dc5ea3f0ad460e0a231082c67f1a8350ca26bcca03700e773a88a38a007383dad8e3f01e8881301ebc617065167f1b03707386bcca838a002b53af68e3f00083dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a32f03be023af6aa4100e73dadd03500f6b41900e760e0d438a001ce3488aa3f000836a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00083488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00f3cc13039c3488ec3500f6be1900e73af6de38a002b52385a03f00f3941203940100f5f01302b53488f43702b536a4c438a002b51eb6c83f00f3be1301eb9c17048329fef837016f3488fa38a004831bcec83f01e8b6e62201ebe2170028021100f6a213048329ff8038a001ce17e22f0014021bcee44100e71eb72500e72385ea3801ce2895aa38a001ce14aaf83f00f3a8130050011200f58a1000e71eb7923700882385f0384900e702112f00e702152200e702172400ba03008e02102400e713a3dc3f00e714ab9631001a17e2cc3501830200f692130001001eb7374900e71a112f00081a02021502046000081c0202174000ba0a14006000181b00e70eccec3f00e713a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f003c020ecd8a400035021000f59c1200430200f6c21300e717e2dc384700e702082f00070700ba041c0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002900000b13a4a433003800002e0114abca0200547300063811000b141500010000090c00000143000100020002105400080611000a0612000804130001021a002c4e++unpackRounds 32 297 0x6020414020f0202040aa00906e74498e78d4f00180000a219f3b3aa40001c0400b20400a23089ff9c0dfdcde78000ba0c89b9d00fb5cdf380007a0000a20bdafdbc05caaec50beaadd6c01d00a2081f017c0c050204440895020800a804ece9c810ddc3c88f00c4c91700c4a329c3a5e810cce49593008c15fca734044f01e49dd601dafee38100a815809db8400800b41e1f00b74e1306020414020f020204160302020b0202080505fe037e0402924adfc0c14e00180000c014b2a9aa40001c0400d00400c02eafa1ea14a1c9f780002012d093841793bdc78000d408a1af9a01aaa2878400c00000b80000ac058888d4400b00cc0a1f0200cf4016063f02b81c0111140f540014061003c70505cc04040402024d8cc9f59d0018019883e64000db00001c1d95acdf44001c04c3aac32c8298b61ae8a3abc000200000d2c0c6fb3100b70000140000fc11ffb4e44402d303ac94a506f78d94089890a7c000e407b1a0f64000ec381e00ed011700f1041900f2061303fd3419083103fe16132503e701040a3b190a041052c1eeed4f0209aaaef00bbec6c270010fab17010fc6168ba8825200f019eecfaf400113c779d3fb07e696e487011b1eaead84019ccd958400ae02b2c0a979d3f97400fc0000f0d5a6bc3100c912c3cc8061cee2cc800f00f00c122f0700f0041f00f10001f218020202135300d610032103120506240a01fa081f00f709d298e041001f0ae7b3c179d3fb02fa9ae41da984fa14fd9cb81db7c6c508f40023079ebca979d3fb7400ef00001f00002b1ae5b5ee04f1b2f780020003c9d6c979d3f90593a99c01a4f4a601adf9a203a1c9fb09edb6e3168cc39610f41000fb0c1f0a00fe341e2f046d16010b0e0b0c090a00070206ce01060a022e081e010b04b6f784440267a5000219f4a6e817ddbb9422c4eed500f4002309fedb8543011a06cf80c440011d1d92bfa2079ebcab840256a9f5a501e6cae27400db07ebcdda06bba1b20ef5cbbfc0000c16efa28002fa9ae28000e604d78bf44006010d0f010e0a16030112041f01131206021a215504820e047801000f0a1314011c0f00ca000121fab2a4340121e78bae32015400020008aaa5b67502890e939fce44016301e6cae04808013515c98bb606cf80c604da8dc74edcb300ff011608d0dcba40011a0786f09c40120129011f12012e0604060204021a268f0b013302002f170257041f05630385ffde4c15fa0daac6ce4101480216014ad019014a0014014a05c1f5ea06c0d8a580014e12f4859a07989a8c4999c5ba013103a6ddaf0a98d78e0590f1e905d6c1d779d3fb0cf8f5ea06d5a2e303a9b8a30bbdb39a14f01201200f1101210f01191a2b2e18042c0f190124041f042e02b2d89a41025688140137060139f214013904006c00013ed80b80bff40b80bff30202e8afcc01d1d2d10793c8bc06c0d8a701e9cd8d000892ada40892ada3010e85fac81dfa1f01140f1901152c1f4d0210fcffe23f0123c40383d1940383d1939403fc01011fac04d3b79e04d3b79d9100ae0daac6fa05ede3b005ede3b1020077ee9677ee9505f508a485dbc20685dbc1000de78be0c0af04dfaf95c43f01070402f9010109e81401a102010ab41402ec0daac78048ae02ec0195f7be4f0106a9f0230211b21808c70be2ecf047018b0cb694ba48ae0da91cf6ea3f020e8bea2302110802ec030109b81403e60be2ecf848af0daadec42f0106941403e70301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f0210f2f023030dcd8bb83601a102010a961400920adfaaa248ae01f401bcc0e14f0107bc1409c4020109020abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f0210ca140213e01808ca02010a9a1404e209cd8bc848ae01f402b0a3874f000907cbf1cc4100faf3d32605dc03010ae81401f409b5f338af0abe02e6a4834f0107a41403e8030109f21100faf3d32805dc08c6eaee49ae03e80388f3df4f0107a81400fafff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0107cc140213cc1800fafff1d038018b07cbf28048ae08ca03eab1e14f02108a140213f01807d002010ad21404e206fff1d848af01f4a6a48d3f000905c5e2c84100faf5abae3600fa02010af814009206c9f0da48af01f4d0d3a93f01079e1403e8030109ee1100faf5abb63801f406a7a0fe48ae04e204ebdcbb4f02108214001f89f0c23601a102010af614009205f5abbc48ae01f404f8f4f94f000904c4b7ee4100fadfc1a63600fa0589f0ca4701f405c5e2fc48ad03e88c05b7c3e75f0210b214005a01110109941200310211010aac1403e80589f0d248ad00fa8e05dac2c15f0107c214005a01120109d611010a9c1a00fadfc1b4395200fa02112f00fa02152200fa02172400cc03009f02102800fa8c06a589d15f0107d1ea2300faf8d0e63601a102010ade1400010004c4b8a2575000fa0416113f00081a02021502046000081c0202174000cc0a14006900182100fab8d29b3f004702038b8ad85000010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0f00060000070600cc041c000100010200461900010f003f8e06c2938551006302f7c28e000161000e038b8afc43003200000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f300063811000b141500010000090c00000143000100020002060a6400080611000a0612000804130001021a002d4e++unpackRounds 32 136 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a61202018c030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f010e0100c9048afbc80ff7ffc48404002b061f038f0412002da7fdbf15aaf8cc1eb5aba100ae95b41202060186040402a803080412007101003f15fde1fa1ea2a3be1387c4b000380900390e78050640017301047602003e1990b3be1cb7cfba84003e03f8c2b6400046090048780623045b00009504004a040056e5cf862fe2b3f201fae6ed01cfde9900f100420ad5d9824007004a0f009c04037f022c86deff53001400004c2bcdfec2058db8b105d7a8dac000440000500d00510c13005208060204025000520e001809fa84b640005209a1ede105a6848804dc93dfc0004a0eea8eb240090052060204044f00a536ba9bb94a00180000522abcafea0c88cebd0191ced8029f82ac01f00046001600520f01620500540ce0e5921ce4ecba840054018584c944003c11d0ef8e400058521d005972092400b406005a079dd1ac22a880a08e005a06c89834004203b0d18613e3b1ee810e010e061f005a39dea2af4c001800005a23eee6d401d5928304b5d5ce088efee301f0004e0016005a021f02070b00b605d6eaf81cffbdec85005a0bdaa0d54400420292c2df1aedac88800b005a0f01a60000010240012908005c01e1b7e020f4f18484005b0fcfd3ed44004403d9a99320a9c5d480005f541e00606c0a0602040a000003040102c500ce3da9c4a14800172fecba22a6bcaa01cef4f20880f7c011819f9304f0005700006324a59df401aba69e800067361e0068125a0b0602040c020007080304d600f0040628006f0000172fecba3000709a96e40ca183fe15a1abd1b10068cedcab31007002b4c5c705cbb2dc80007c38012e007f085a0c06020410020b02020208d70084041a008341c9d0df4100180000861abb8d30014f09baa3a241009622b9d6fe48009900007a00006601fac9fa04fb8aea8001008d011f008f0a0206020a4e0f7800910700930402043e00950b94b1e413cbeb8e8600b1f91700b1fe23a0b9de07d685cb9300790395e8fe40006555d5d4300a009e011f00a0060208024e11087c009100000f0610000100140001024498e78d5e00180683ffe818dc9d8a80001c0fb5cdf544001c01e49dd829e2b7800ce6b7c701aaa2870c89b9d00aa59bf701a4f4a60395e8fc0481e9fa05caaec50beaadd661cee2cc0009b0948d09b094e2002bf000053800000001000000001e1202060ae000070604020204020602024e13b1++unpackRounds 4 4 0x20406b1c78e61cee3f201a0010400040204f386b606f0001c01a614018c0264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a61202018c030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q5:List Round:=FullCountInput.inputs.zip (unpackRounds 32 302 0x1602021702501004c302072f04c20d0b009f0a13a4ab4f03de0ecdb53818f80de48538002c0bc2b732e5d032e5cf00003b98a413a4b002f802f60ecdc2380f00e531e5dc3f1504bb060c020405d82d7f1b00f257582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000201328adc0ecdc0aa18e30de49a380c00e3010027cef65f1804ba05c22f160c3e0f00f20d0b0098140de4954f08830bc2e13805f10a96d3380b510600368f00020129ede20de498a0000f080f00e30100219eb0166f13002d081f00f2ae101c02d60f05aa070b00981a0bc2e94f00450a96db3804bc050036b31100f2c2bf00000121ccc00bc2eeb900bc081100e31bdbb83f1900f29a1f1502d60c020205085f04bc0600f20b00981a0a96e34e1727b0bb2900e3e31a03ca030036830002011b9a8a0a96e8a309880006b0c8470e00e316cb803f160120040205804f1504ba0e050202045f00f20a0a00980a06b0c14f159c05c2eb01005800e3a71802dc00003606093a15b6f606b0c660000fc2f8290b00e30100001297ac0a7f160b320404d63f4610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc405c2f6600e000590bc380e00e30e8e9a3f1900f2c01f4610930590b53f0dedb3cb2900e388fd290fac03baf90002011187fa0590bac8000fb3d6290b00e30f0c07d2ee20180fa204a62f1603c80f0fa10c0e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e50002010eb1dc04b3d4b10deb048992380c00e301000898d25f1800f204942f460f9104898d3f1253bba32900e3891a02c7ed9f0002010bebde048990b90de003bbb0380b00e30f0b0baafc20180f8003fa2f1b06800f067f55180a00980a03bba94f0eab02ba9138075901edc33803c60100e3d101020009a5d403bbaea50dd002ba9e380b00e30f09e3e7f420180f6b03d42f160ccb0f00f20e0a00980a02ba974f0ccaedcd2900e3f51a057d018de500000106f8c402bab802cd01edd8390800e20f02a003d9d832140f4a121f00f0ba104700f0edd32f00f0c2ff2900f0018e8900480f127ee9270bd4bdca01edd650000fc38a290900e0a21f008fdab6201900eea81f4700eec3852f00ee018e9338057c7f8f28057c64bd00000104b4ea01c388b8000f018e9e380c00de01f5c03f1800ec038e2f460490018e993f048f7f9928057764e128057744f500020103b78c018e9cb801ef7fa4280900dc0f08d0b096201900e9f41f4605747f9f2f057464eb280574459928090f01003c9f4600d0e5c87fa24003bf64f6280700db0f029173be211803a302da2f46057364f12f010545a12800dbc519090700278b000201028de864f4b703be45ae280a00db01004bfc4f18057202c62f1500e90c1f048a57582611057245a72f0a623ccd2808fe27180803188101020001c1aa45aca909123cda280a00db010033c44f18057002a02f1602b90f00e90e0a008f0c3cd33f097c27b928066518a3013800cd10d92704b98d903cd840000e27c4280800da9000000022b40e7f13002d1002040202866f4600e827bf2f00e818af2801e0000010fd025601180ddb0000015ecc27c297000e18ba280c00da141f1a01d0f21f1d039f57582f1400e818b52f04a2001187024704be0dff2703a0010008fb00020140ba18b8b6057d001192370a00da01000af04f1900e8d81f15055d0f02620101d503039b0e008e12118d3e056d0e892806af099f28039c010004990002012cd21190b601ec000e94370a00da010006a0145f1300e80a1f00e8be101e00e80f00e455150a008e180e8f3f000e09a72800dabd1900010000e4038f0200011f880e929401eb0009b4370900d90f05b0da1a2015046b040201aa4f1a02ad0f00e70a0a008d0c09ad3f01cb04c52800d9b3000239002e7b01000212a609b286000e04d2280b00d90101a8084f15002d120201842c5f180001021f01cb031200e404cb00014f010103bd2602a70100019f005603a51f00020109ca04d08702bc0003c8370900d50100543f1800e26c1f1500e20a1f00120000eb00002b55150a00890e03c13f01d3a91900d4411802c504001105b003c64402ad0001b4370600d30f026a1e10201300e00e020402522c147f000d0d00d30600c50e0205020657002e57580055460a00871601af3f00f1491800d2231801ab0100202400000101fe01b28300c556180a00d00a182f1300dd06020402405f00dd0b0700d00f00d151522700244f100a0084044f2f01632b18000f04014b0600ca2c01020052540073001938170800c7010002064f1300d1040212021a2c167f000d1c1800c90000260a14003a02013f3738280029351308006e311f008f09002800a70817007732023638000f0000143608009a0c1f00010908008d29062f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 473 0x160202170250000d05260cb9018701884f01d185182501410a03d5d29d026f009e851a0b3b05009eb10222028263afda3703a8030e0df904a8a5bc4f01f202c8ce9b430d01c301e5aa984f082786a0d85396f25cca802087a403d5d2a001f00010038b8b90483101b4179a84944f0dad052905050a0be8474f2e00010f0c9183018430083a811822013104038b8b8b5f01b8f7c2b93901b8ee81c93901b8cc95290aebcd10110d7a63a8f23f0601b9ae1f01b9b11801b90388a9966f88b37bb1a0038b8b8ee00010f7c2c6392c01a3d21f3301ae16020bcc445f2801690a00073f00137f01803000d47d172001181802f7c2c15f01a7ee81d13901a7dbc5b3024900ae0190fd9f4701a60e10ba0e01a688dbc6310401a6f9fab002c9a74096d99f01a00284c1c602f7c2c4870010ee81de39290190159f89c41a5f2c0001020bca424f24015b0c092f1bae797a2300cb77171e011a1202ee81d95f0196dbc5bb3908e002008893150178006bcacb471601968fde843f0196049a859c02ec82c7830192b79aae02fa9a9b74016debd6a60180f79602ee81dcb00010dbc5c83927017a13ab913f0303002500400f04420bb0403000010a1c1a1477782f00bc75171b01081202dbc5c35f05e306007c9b11008d060172bf11018264c88d3805f70a0fdd0501829daaa83e0182d627e1fb029fc9f001c2ffefc60161e4f7d002dbc5c670041902a0ada8481d016d0f015111c4e5c04325017c0f04a10b983d301904680f199d0b171322777800754a1a01011202a0ada35f09a0070077c71005b6030077810024177856fbe937030a0908017201b0d38a4f02f607017001dcb59a02a0ada68510c501fafad44823016a0ff1e2b04f074c002401770afe3c3f1904420f12c90b170957757626003873111a01000e01fafacd5f00a6f3f889390168dd002b17050dd28b37044d0809016c06d9cb8c27e1fb5cca806f88b3df016ffcd8da01fafad2770010f3f896391d01650f01380ea4f3ee42128c001f0a5d0a1f05d60ae23c3021053506002f159f04016c6b161900fb0801f3f88f5f0a49030073e714018100016bd382f9350337000fdae44703016bc11f069405dfeb9a23888c01ea81a15396f201ae82d427e1fb36d5bc01f3f8940dfd0efb0001e6abf2571d014d0f00d80ce9dbe2412101590a1f1285020aca3b4002ab0a13029e081f08e16d6e211c015410020e01e6abeb7f016b0000658517032ccceead0149053021b19a370402bb0f014a04a9b2e85396f273d5a801e6abf0ed0ec201d38390481c0146a8000bbf84ba0e7f20015610020ab6375f02a50a1302980a1f0b650706a9001600e61201d3838b5f0066b91b0144971a064e000d6002a6da8e450171c803fc9bc1520a0d5603b2c4805396f228cef001d3838eef0239082201410aa3df82145f210151020aa2374f1403c71a1f015007082703c7080e014d0f04bc01cceebf46029a0600638111028e02006395150c10030063a4ff2303c50a014202a9a2c603fc9bbf0491f2b22ce0d801cceec404fe0e5a01bb988e481d0134099fe0fc4f210001020a92364f21013d0f027e03013d031200d31a01bb98875f0010aad79d39012da31b0b1307012dcf1003b6080130f91a013003bfe1d001bb988c85063301aad7aa480d012c0f012d099fe0371115021b013709fa343f160869021f01390a00676845003565161200d11a01aad7a300007f005bad19012bf31b11004cee933801530703b1c91c012b02ed85b801aad7a8840628019ba5b8480c012a0f011c08a08ce6470854011b013509e02f1501391c02153f0dbc060057676865371200cf1a019ba5b35f0fd60183fdfb48005c0401298512070a1c87fa3805084c9f1f0133b301aff6c2019ba5b6960ec60183fe88480b012b0f010e07ace4da471c08400f026bc634210c04cd0f07191317001700083c0101390a1200d0180183fe815f0f9e7fd48d38108f73a7f938108f6bcbf33805071901f9faae6f88b17f012b03e2c6800183fe8684000f7fd49a3816012406c198b04f066e04180b4e09ac343f5301317fd4933f013173a8813801316bcc97380040000122060262f1fc2e0131c6b9b67fd4986e000f73a88e380b01220f012305d9a6f4461f013109922f013103220f2d65662f012c001100c91873a8874f01316bcc9f380f2767f1280260000122a3170131fa1201310c025b03a7c5f673a88c79000f6bccac3815012204f8c69c4f200131f8332f1905950c092f0dfc04012d61161100c9166bcca54f0df667f1b1380ef160e0c53806dd0000588716012f018af1fa01d2f8fb8b05b10381e4a66bccaa790af767f1be3813011b010004aaffe06f190129041f02ad08de3331140371161f024c0a012461151000c21667f1b74f025d020053cd0102340053a91808c3003dadad47025a09011d02d3c5de67f1bc7e06ba60e0da380b01150f011803edd1fe4503fc001a012108c42f1501241a1f012501058b636422003261161000be1660e03f0aae00004fb3170115cf1a089f000890dd47025a06011d4a829460e0d86e06a3004dc6be470b01160f011803b2db9c10551602500f0125aa1415024b180202114f00f103003563640061461000bf1a4dc6b94f01943dadd7380116cf1a0065000040598bc034024dcc1401011d24d8a44dc6bc6f0684003dade44714011702fcb6d4185f14023e0f0063943226160345020d100d0e0b6f055500005f60440237011000c0123daddd4f0246040051d712023b000051b316037f000191a886570130000236018bb2f801a9e3a101a4d1824886ff00f00110e2d1b43dade262065f003af6e4470c010a0f07f5c8add8064500010316021b07f6323f1506380f021f0007365d5e230322050e00b3103af6dd4f000f36a4bd380048e9002a08242797ac370329c5b0ce01c5b0cb0101cfa2d63af6e200f804050036a4c8470b00fd0f06de9eaed60c441502140f07fa07dc303214031e160b023f0522005d2c0e00aa1236a4c34f0041f31a00fbef002a0520679ad837021c0001060189dbd236a4c67502db080e00f90f00ad01f699a8145214051a0f005f07c42f32150318020b2f01050100715d5e00005b550d00a8103488f9005f042529fef73700350200f99b14041a03003fbd000233010619f2fe3488fe66000f29ff84380b00fd0f00f201d393b44217010d0f005e07a82f3018051306032f051102010759150d00ac1029fefd005f050e2895a3370503020043e1140315000043b6e325010a5cca80018fafcf000193d0ec29ff820001f302242895b0371100f701b4dc984f1801050a020207902f6f140205100202090202087f020b030104030c00a6102895a94f02052385e93800f5871a002300021bcee5560207a932e5cd000185a1842895aec2041f2385f6380e00f2010001998cfe087f160332040c0206f65f150201121f01015b5c24003059150c00a3102385ef4f011600003c9116003d021bcf89005702f21b83a6370304021000fe23d8bc2385f46004191eb79c380b00f20f00e90181aaa010511402020c1f005d06dc2e1440000d0d00f30600e514092701290100315b5c59370c00a2121eb7974f03191bcf913800f1cb1a001e020124003c95002000ff33aebe1eb79a6402dd011bcf9e470f00f3016cfed4165f130102081f005d06c42e164106000d1c0202174f001e0e02070a0702067501010a0c00a40c1bcf974f003f0214003ed31100110100f1b91500230200f1a3f900015195fa1eb0a732e5cf5b81a21bcf9c04f3000f17e2e0380e00ee010059daa4046f14002f040202040c06a62e8f4700fb17e2d93f00fb14abc138004f0100ec9d1500230000ec8b32e5d24600fb4dffc617e2de61000f14abce380b00ec0f00974b8ce4301900fb068c2d3f190001021f004e595a00000057640b009f0c14abc74f003f0214003ba51100400211003bad140001000de3e332e5d032e5cf000044818214abcc03f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac413000102060c020405f22d8f++unpackRounds 32 461 0x60000000202020266eeac01a4f4a600f0050028021f002804c3aac508e98f828b00280c04bb05dfeb8707ebcdda840700280f005c02002a0a98d78e089890a70cbdf4b001a544ffd63300300ea004040250015f0613003502fa9ae20c829af43bd9f0b3003b06003d0e9405064402f6020272088cf4bb43004c0fcb928a4edcb379d3fba200460a00470c150048070620014a0000490414004a0200114edcb330004a79d3fb4edcb360004802848aa040004e06004f06020e8c08066801e004066aed93974999c76600510de4c7aa03a9b8a301e6cae005c2eb4999c703f00f00520f1ea004005409006b09ae84ac44005401dbe78d43003d04b3eec84000580600590e8c09084c01cd01022100c20400c60400730de2f9bc44005c90dc9d34004501e187f40787dbe480005f3fb9f3e04b00630e860a0602040c000007020402d5006707006a0100170392e5e94000694999c703bcef8206cfd4ebb0006202d3ed9b0b81e58479e4beb00074d41e0077120df40b06020414890247041003ed010402040cc3b7b95900161eeee40ea1f28a03faee95b000126e9bf530001200007fa3fdd2018d8ada2fa3a7a000629eaeb2310089d41e008c0c1c06b9f20e060204120d7001c600008f0406eb0c00913cc4e01eeee4610092000019cfaac93cc4e05de7b20ad5d4e66e9bf302a4c9f305f5008b0390b13002c26baefc02b2ffb6700095d61e010096041f0097111302da041504a70402070e00990000ae09eabf944300b605f388f24e00980696d230007bd299f874b2c56baefc9406009e0f06009f0a0de8124f016210151a520603043000a40000a70fa4c68d74b2c553a7c30c8dcce2ed001e8feca374b2c56400aa08d58f8e03ee99ae029cf6fbc000bf00019b93a1aa3000808eded801bed6c003e3f6dcb00800b73ab0838c4f00be040de8134d03b21204010b451b3e06120400c604082f00ca01001653a7c33000ca00001f038d9ee3430101cfe68a06d7dcce05ebcbee06fbb88f00f101e00000e3028eded835d6c603d5c19907bff0a41eeee45bb3c301bf8cac0af60d00d90f0700dd06120dce175f01d91602023501d10e00090a400902fc041f02cc11a1f8cd4100f20001fdaf8bce3003780a00e603cffb904001220304a99dd02507da0000e635d6c605acabb1068ef8feb000fd6a919530031d01918bfb3cc4e0018feca10395f6c400f01200f2011f0600f504020a02040dce1b089f0655061e0993040001320704e30f04de01010000011604cad0ea43011e02e8f2ec4d0125e713012503e5c8f0058ff2f18a0025088cabbe4000db0183af9b4000bd8194993401054282833300dafab1a83114010c010035d0c1d66f050113081f03c1ce1e21025802120603020b0e7e0260000a09260f020e128980f1460e9f06e0b29a43001e0382a6f943080107a1e1ea43016604045f09012500014205f6ca8e43014203a6bce94002adb6c884199e86188ba574b2c502b9f7a002d7e3b305f4011607f1dc9853a7c371de84a01b0137a61f11013c14060db4225f02aa0d02b60013510e0e17550f00f10211014b000017000d7d00014a00001f0492bff343001f0006de0691c8f040002607b3bfb540002601fcdec34304eca6d0a231016b06ddd2b204b198be059dde87c302d100016b03a0ffc405bc9e974dea9d098ebcf243a89e1dec9306fd014e05bda54dea9d02e8ffa2a41d015f011f1501640a1f095f0db42706410b06a9140200000b0c6f0d82041218031a0e139999eb5f09e686a0d804e990fc7010a60a017702a29fa44001b90409b10b01740001930586e89a4403840495d8d64b02019607b7d2da4f016626af8a188ba502cb9cdd0188fffa02c8bdbe04e3dc9107f0016a01f9e48843013a0581bed6401c018c0f018d318c89b0470701960f0352b42c063e0b03511a020000135f01680501086b1219019d0f01350416a9ed875101ab86a0d830019c00001d01e5b5cd4301b29c82885ffffe60002504e5d6e340002530abe23301bcbf8fd630019d00005c9781943105f202d3b9b04b00250003aec31a002e08c7ebd44001c52ce7e7300e598cdf83300901c306ebb2dc4f038f00019f6cc5c9330385abecb81ccf8d92702801ae011f01b212141901b1061f001c0da0333000060614110a4b0a0007020600037f1b01cb0f03c40601d396d8dc3101db02b3b8a34e01e2d61201e206ba88c407c69fc78a002f03fec1e04001e805e6f1d24b00280001063a06afaca04f018ebdbad2310169048cdf83400c03ff04d2f3a84f01e9f0889e1bfda56001bcc2ea28015b0395edda442801da0f01db2cd4e9c8451101e60f01d20d9e363d1d04080f0d3c091b01f60f016f06000104b6b2f77e0457000132e5d002afc2fc910025000b5c01ae82d427e1fb0496faf6b7021401b1a7f043020fd70f04510499caf04e0480080e021606bcc4de4f0247f0889e02e9979574021698160102160591c2984dea9d01929eaf08bd83c2d43101c60eccf83039020b011f2802120f01e706020d843f0204168422045d1a05023f0d6a0c0921027200320474121f022aeb1101060000ea9d1006f501dcc8f24600240598fc9c40023436af823304b305c0de984a030238039ed2825396f206afe6ccbf0238000703090d9505c1cbf04e04b7a418023af41b023a06ffe0c202e997978b02560380a19a02939ec58301d904c2c0be02cff5b58401d80301bff8c6f43044023428dc98d04f32023f0d804602041611028f02441502220244170204341a0b390e1f0995050204312904a70f01a8081e00f4e2f52000f4c114093f0000f4811404c8f4ab9a3c02530004a003ba9fac4c04cd080e024f0783eb964f04ca8619003007024f0680cacc4d027d00002c040d024d0497a28e4f046f01f2cb88440906b2b0d202e6a9d170022fed92d8000005c5e38090410240a01f00ab2586c6b002060a732f0248041f054902020ce64e02110402041a020202150401f102031c101f048a0f063f1316133000570b020a300157a9022537062c06022f00e9cb14024da31805ae000491d246027905f2d3da01fea8bf4096d9b1024d02140b060681e9f04c06f8a819090d0b024e0a022c0106f6a81906f605024e04d3d6ba02d783f68e069a9aad843801f000024802818ba203e1a2bf85021e07bb8192400235929edb0195918270000b0589f0d64148023f8e1f024702000806113602411202060ccc536f0001013201f20c0000000902027f024801a701a840013ea51400010132019a0e1f06bb011300dbab1000eb021500db931003550300b854abe0310e024f038187f273a3a80193bce2bf06bf9e1a024f03a194a847021e00024e95f5e03717024eadd6e230abe45396f24096d9199e8601e0979d04ff022802d783f44401fa0585a1a843002e04dfc1b84546023421fbbba24f000a020467002d0236041f01f60ccc5535023e0101e81c132d02321000050603026f06dfa301a40001a1673301910804dfc1b35f0010c4b89b38022bd51b010a0000bf0192fad0440472ce18066a05022e049ff4da02c8ce998e04700b05022c06e0bcf204cbd67f025ab889a474a59f6405022d09c19fac0183cd9b8f02132396a73401bcf2f39804dfc1b67005b304c4b8a8474202211f83f8de185f0318013502290e1f02cc0cb254144020000d1c022f01f7220502021557042c0502a39b019c36011799123001830804c4b8a15f00010300c7dd140214e51b00090000b60290a19d01c5b0c984043c080502180887b18802ec82c58f043e0a0602150b8dd2aa74a59d7f0241ffa1ad33042f0005021704eeba800186a0d86f88b30181b3bc04c4b8a604ff0374000004b79fea663c0206dc1f020f0612390001020a06020ca052168f20000d1c0202174f00271402020f45020402000c95019633007293152c016a1404b79fe3000001029f00b9ef1701f50103d5d28b5700010001aec1e701a9e39f97022400024900002a000501f808cfc3b402c9a54096d9af0030030b01fa0f01d501a9b78209ea8402fa9a9b6f88b3e001f903c3e48427e1fb7a01dad4e3e804b79fe8700010f8d0fa393801e81c95f7820e5f350001020402020c984e7f3001a608000502025f0058018d018e42006d8b152901570c03f8d0f55f00d50000ac97170010011400ac8afb0231009c010059eef255002ca9a2c603fc9bc1018fafcf0001c5b0cc01c5b0cb015195fa018bb2f801a9e3a101a4d1820495e9a619f0002f02c8ce9b43002e049a859c02ec82c727e1fb029fc9f001f9faae02c9a74096d901aa91f86f88b102ebd6a604cbd401ea81a15396f25cca8001a9b78009ea844589f003f8d0f800000033f3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462320001020a02020bfe4b7f++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20eba010200020205a1cbce018ffbc009f80018040203f080a86a001d04001e1a0ea002040000020490002139fbce310026040027080ea0030652002803b684da01aaa2878314002701e49dd602c1c6e68f0027020000000202020266eeac01a4f4a603ac94a507d1f8e21ccf8d92000044ffd6e01202060ea00418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20eba01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q5 : Segment.Describes 6 13 1330644130 1417710524 2 (result 6 13 plan6q5).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q5 : Segment.Describes 71 13 1330644130 1417710524 2 (result 71 13 plan71q5).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value5 : ones 6697415 (unionWord (result 6 13 plan6q5).2 (result 71 13 plan71q5).2)=6646449 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual5 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+5))+87))).card=6646449 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=5) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q5 good71q5 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value5
end PrimeFourthUniversal.Cross.Split87
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card=6666680

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card=6648610

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card=6613487

private theorem add_counts {v6 v7 v8 : ℕ} (p6 : v6=6666680) (p7 : v7=6648610) (p8 : v8=6613487) : v6+v7+v8=19928777 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  exact add_counts (v6:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card) (v7:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card) (v8:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q6:List Round:=FullCountInput.inputs.zip (unpackRounds 32 195 0x218021104504100e70a96943f00f3b81306510de4883500e70ecdb637008713a4ac38a000e706aff23f01e8b213001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f01e8901300e70a96d63502b50bc2e437016f0de49638a002b5058fe63f171ec2c02200e706b02511d40a96dc3802b50bc2ec38a002b504b3803f00580590823100e7c2e426048306b0bc3702b50a96e438a008fc0488be3f00b104b39e3102b50590a835081605c22708f806b0c239a10c7fbada2f000c88dc2200a104b3c23500e70590270b9905c2f439a001ce02b9c83f0d5abaf6220d5989802600e7b3ca2801ce0590b638a0048001ed823f00b3b9e42201ce03bb9c350d518986280e30b3d229a0064201c2b43f0e2ded9e220aaa02ba8a3500e703bba43701cd04898e389f047901018dca4f001501c2d231039401edc435047602ba9237008803bbaa389f0474017ed03f0015018de631039e01c2f6350a9d01edcc37047102ba98389f00e50164a43f01dc7eea2100f28a1700e4c2fe2800e4ed19a1054f44d82f00af64c02103987f8e25054f018e923700e3c38629a0046b3c842f001844f621054d64e42503897f9627046b018e9a38a001c426ee2f00543ca02100e2459a2500e264ec2700877f9e28a0054c17e42f00ed8c12054b3cc625046a45a227054b64f228a000e210bc2f0013188221001b27b02508bf3cce27008645a828a002a60dc02f07f010da2100e218a62501c427b827024a3cd428a000e208de2f00ad0dde21070810fc2507bc0118ae3600e227c028a0038503fc2f005408fa21045e000e8200015406da118425038318b6284900e20f0d053e0f2400e202f22f0054049821038109a025045f0e8a270087118c28a000e1601f0054038e2100e004be2500eea81800e00e90289f01c00f00537c1300e003b42500e004c62701bf09ae284700e00f000c0300b3021000b3041d012c02181b00e01d1f00531c1101bf01a22503f703ba2700370000d204ce247300df0f1800010200413f001000031a0211002b421100ecaa180356c2194800de1802020f4f00dc02132100dc02152400180c1302cc531b1600010200493f00162311004c00002b2411020d4a17008701b0020054581800d5101f1700d32c02110402041c7f1600cd471f0001060c00c72b1f01b2011900c12c1300795018006e0138211100bb0f000708111100b52a020215045f00981c0202174100900a14004807011c33180600010f00190900260097081600dc320228000c14150c008d061f000100070083241f006817021a3500010300711d1e27001a1b1100460a001f010014020025000a1014003a0000090c140057020202044a000104004c1a042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 212 0x204140211503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48ad02ee8e078fe7b95f04a7dbc58e320109ca1800faf7c2ba3800fa038b8b8c48af00fab59a8d3f020b02a0acf0410109b41800faee81d23800faf7c2c239a900fa011f01f4bc9ccb3100fafafa2213530001099415004c02010abc1400faee81da395000fa02042f3602df0f00fa8c07c9e8ef5e002d01f3f7de4100fafafac03602da02010a9c1402da02dbc5c4485000fa04142f1802d156532f1600010f003f8e07dd91d15101fcba1400f4f3f8823602ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060a2f1700ec2d1f4702c4ccedf03f01d8d382d83200ece6abde36114501f3f88a4702c4faface399f07560f01eeb81001f48e14092201d382fe45066b0200fce414075201f3f89248a101d8aad6d43f00ecbb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e44f00ecaad6f03200ecbb97fa3600eccceeba3801d7d3838c399f02c10f01ebb21000eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f005c0183fdce41065a0300f9a61100fa9e1a00eabb988839a0065773a7b83f00f6d3e2220d8f0200f8f412026f0200f9ae14065501aad7a448a000e96bcbd83f001573a7d631001e7fd42503930000db0183fdfc4400e89ba5b439a0039d67f0ea3f00156bcbf43101cf73a7fa3502b67fd48e37033d0183fe82489f00e70160e0864f01e367f1843100f5981700e773a8823700e77fd49638a000e74dc5ea3f00b160e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e74dc68632056a60e0c635065167f1b03707386bcca838a002b53af68e3f00583dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a32f03be023af6aa4100e73dadd03500f6b41900e760e0d438a001ce3488aa3f005836a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00583488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f005829feca31039c3488ec3500f6be1900e73af6de38a002b52385a03f00582894f63100e729fef03502b53488f43702b536a4c438a002b51eb6c83f01e8be1300e728959c35048329fef837016f3488fa38a004831bcec83f00581eb6e43102b52385e2350027021100f6a213048329ff8038a001ce17e22f0014021bcee44102c3011200f50000e72385ea3801ce2895aa38a001ce14aaf83f01e8a8130051011100f58a1100e71eb7923700882385f0384a00e7020f2f00e702132100e7021524001603008e02102400e713a3dc3f001514ab96310051011000f5cc1201830200f692130001001eb7374900e71802110402041c02021504bf00c21c0202174100ba0a14006000181b00e70eccec3f00e713a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f003b020ecd8a00016000f59c1500430200f6c21300e717e2dc384700e70f000c0300ba021000ba041d0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002800000b13a4a433003800002e0114abca0200547300113811000c141500010000090c00000143000100020002105400070811000a061100080413000102021a002c5e++unpackRounds 32 303 0x602041202020f02040ca00906e14498e78d4f00180000a219f3b3aa40001810cce49544017aa3228cb1b45300ba0fb5cdf344007e0000a20bdafdbc05caaec509baa3a202b08ab401f01d00a2081f001c0204250881030800a804ece9c810ddc3c88f00c0c91700c0a318f6c1d253009015fca7a7440078e49dd601dafee37100a808f6e3e8440800b41e1f00b74e13060204126e028000027a0b020208050660060483084adfc0c15f00180000c014b2a9aa4000181ae8a3ab4400180000c01a8dd7f24000d81793bdc74400d708a1af9a01aaa2870c89b9d005f5fb9401f400b40000a8058888d4400b00cb0a1f0200ce4216063f02b70201c611110014081003c6041c03d00402044d8cc9f5780018019883e64000da0000181d95acdf44001804c3aac31199f58a80002314fd9cb819c0c6fb8000ba0000170000dc00001b12d0938450de9f7000d503ac94a506f78d94089890a7c000e007b1a0f64000ec381e00ed011700f10a1800f20503f73619083101da1e1402f4061104053b1a0a040b52c1eeef4f0205aaaef00bbec6c270010bab17010bc62b88c4ba19eecfaf920113c779d3fb07e696e487011b15a692944800b202b2c03400cd03a1c9f94000f0d5a6bc3100c90ad7fea661cee2cc840f00f00c122f0600f0041f00f10001f21a1401f20c15030e0506240b01fa081f020209d298de41001b0ae7b3c179d3fb02fa9ae432a6a1b21db7c6c504f40023079ebca979d3fb7400ef0593a99c40002b88b59c3500e303c9d6c979d3fb0593a99e01a4f4a601adf9a203a1c9fb09edb6e30cf400df0ea0f5bc401000fb0c1f0a00fe341e2f04591202020d0e0b0c00090208be01060b022906042e035604b6f78443025b010231d1e1fc22c4eed5a5002309fedb85430023cf80c43100fa00002b0bdbabe844024ba9f5a53400f40000fb07ebcdda06bba1b20ef5cbbfc000ef0cd6caf202fa9ae28400df04d78bf4400601080f01090a1602010d041f010e1006021c215604651a1e04650a171301170f00c5000d3afab2a235011c15f9b8d241014c020008aaa5b66202781b8c95b845015b07989a8c4807012d1d91dff604da8dc54edcb3bf010f08d0dcba4001130880c49843120123011f1101280604063f00071a26200b012d02002f160248041f14e80385ffde4d00f51398a9fe41013f010141c41c0141cc05c1f5ea5401458b1301451a8c9fa64999c706c0d8a503a6ddaf0a98d78e0590f1e905d6c1d779d3fb0cf8f5ea06d5a2e303a9b8a301e6cae009d6e8ba23f71201170f1101180f01101a2b2e18041a0f19011b041f13b902b2d89a000061012ba612012b020122012da213012d00031c01013218e7cbcc0b80bff30002e8afce01d1d2d10793c8bc06c0d8a701e9cd8d000892ada40892ada300010e85fac81df71f010b0f19010c2c1f4d0207fcff2f0052000ee6bdd80383d1939105e91189cbca04d3b79d8401071398aaaa05ede3af010277ee9677ee9501f608a585dbc20685dbc100000de78be0d0af04dfaf952f02ec0bad948c4200fae2ece83601a102010ab41402ec0daac78048ae02ec0195f7be4f020ea9f02300f9010108b21308c70be2ecf047018b0cb694ba48ae03e51cf62f0505020ac68be85101f20101080302ec030109b81403e60be2ecf848af0daadec42f00f9cd8b923203e70301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f006309b5f2310abe01110109b81301a102010a961400920adfaaa248ae01f401bcc03f05dc0208c6eaba5102ee020109020abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f00faf3d32205dc01110109e01308ca02010a9a1404e209cd8bc848ae01f402b0a3874f006307cbf1cc4105dc0301090105dc03010ae81401f409b5f338af0abe02e6a4834f0210a41403e8020109f21200faf3d32805dc08c6eaee49ae03e80388f3df4f0107a81401f4fff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0210cc140213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f02108a1402ee010109f01307d002010ad21404e206fff1d848af01f4a6a48d3f00fac5e2c83202ee020109ae1200fa02010af814009206c9f0da48af01f4d0d3a93f00630589f09c4103e8030109ee1100faf5abb63801f406a7a0fe48ae04e204ebdcbb4f00fadfc1803203e8010109c21301a102010af614009205f5abbc48ae01f404f8f4f94f00fac4b7ee3200fadfc1a63600fa0589f0ca4701f405c5e2fc48ae03e805b7c3e94f006304b79fb041005b01110109941200300211010aac1403e80589f0d248ad00fa8e05dac2c15f006303f8d0c041020301120109d611010a9c1a00fadfc1b4395300fa020f2f00fa02132100fa021524001603009f02102800fa8c06a589d15f0107d1ea23005b01100109e61301a102010ade1400010004c4b8a2575000fa041402110402041c02021504cf00d41c0202174100cc0a14006900182100fab8d29b3f004602038b8ad85000010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0f00140400cc021000cc041d000100010200461900010f003f8e06c2938351001702f7c28e000161000f8b8afc34003100000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f300113811000c141500010000090c00000143000100020002060a6400070811000a061100080413000102021a002d5e++unpackRounds 32 133 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a61202018e030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f010e0100c9048afbc80ff7ffc48404002b061f038f0412002da7fdbf15aaf8cc1eb5aba100ae95b41202060188040402a803080412007101003f15fde1fa1ea2a3be1387c4b000380900390e7a0506020260003c0614003e1990b3be1cb7cfba84003e03f8c2b64000460900487a0623045a00009504004a040056e5cf862fe2b3f201fae6ed01cfde9900f100420ad5d982400a004a041f004b020407022c86deff51001400004c2bcdfec2058db8b105d7a8dac000440000500d00510c13005208060204025000520e001809fa84b640005209a1ede105a6848804dc93dfc0004a0eea8eb240090052060204044f00a536ba9bb94a00180000522abcafea0c88cebd0191ced8029f82ac01f00046001600520f01620500540ce0e5921ce4ecba840054018584c944003c11d0ef8e400058521d005974092400b406005a079dd1ac22a880a08e005a06c89834004203b0d18613e3b1ee810e010e061f005a39dea2af4c001800005a23eee6d401d5928304b5d5ce088efee301f0004e0016005a021f02070b00b605d6eaf81cffbdec85005a0bdaa0d54400420292c2df1aedac88800b005a08020204000001028f00bd0417005c01e1b7e020f4f18484005b0fcfd3ed44004403d9a99320a9c5d480005f541e00606e0a0602040a00000304010200d501543da9c4a14700172fecba22a6bcaa01cef4f20880f7c011819f9304f0005700006324a59df401aba69e800067361e0068125c0b0602040c020007080304d6006c040628006f0000172fecba3000709a96e40ca183fe15a1abd1b10068cedcab31007002b4c5c705cbb2dc80007c38012e007f085c0c0602040e02020b02020ad70117040441c9d0df6e00180000861abb8d30014b07d685cb45009222b9d6fe44009500007a00006601fac9fa04fb8aea8002008d0f008f0a500f3c00910600930402043e00950b94b1e413cbeb8e8700adf91700adfe1bcab49253007d0395e8fe40006955d5d4300d009e011f00a006020802024e11088c00120814000100140001024498e78d5e00180683ffe818dc9d8a8000180fb5cdf544001801e49dd81cfbffb801aaa2870c89b9d00aa59bf701a4f4a60395e8fc0481e9fa05caaec509baa3a202b08ab461cee2cc0009b0948d09b094e22af000090138000001500001001e123000060a02020402060202024e13b4++unpackRounds 4 4 0x20406b1c78e61cee3f201a2010400040204f386b606f0001c01a614018e0264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a61202018e030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q6:List Round:=FullCountInput.inputs.zip (unpackRounds 32 306 0x1602021702500f00f910072f04c00e0b009d0a13a4ab4f03dc0ecdb53818f60de48538002a27a39832e5cf0000003b98a413a4b000f802f60ecdc2380f00e531e5dc3f1404bb061f00f2d82d211b03c857582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000002328ada0ecdc0aa18e00de49a380d00e30127cef64f1804ba05c42f1a0e100f00f2090b0098160de4954f08830bc2e13805f10a96d3380b510600368f00000229ede00de498a0000f081000e301219eb0165f13002d0602040205b06f1c02d60f05aa070b00980a0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc081000e3011bdbba4f1800f2058a2f1b0b430f05ab55180a00980a0a96e34f1722b0bb2900e3e31a03ca030036830200011b9a8a0a96e8a309880006b0c8470b00e301000016cb806f170b3b1204f03f1609680f00f20e0a00980a06b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d40000001297ac0a8f170b3204d62f4610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2c21f4610930590b53f0dedb3cb2900e388fd290fac03baf90002001187f80590bac8000fb3d6290b00e30f0c07d2ee20180fa204a82f1603c80f0fa10c0e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5211347b1da04b3d4500deb048992380c00e301000898d25f1800f204962f460f9104898d3f124ebba32900e3891a02c7ed9f0002000bebdc048990b90de003bbb0380b00e30f0b0baafc20180f8003fc2f1504ae0c1f0e9f01067f55180a00980c03bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380b00e30f09e3e7f420180f6b03d62f160ccb0f00f20e0a00980c02ba974f0ccaedcd2900e3f51a057d018de5381060f8c202ba4002cd01edd8390800e20f02a003d9d832140f46101f00f0bc104700f0edd32f00f0c2ff2900f0018e8900480f0d7ee9270bd4bdc801edd650000fc38a290900e0a21f008fdab6201900eeaa1f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380c00de01f5c03f1800ec03902f460490018e993f048f7f9928057764e128057744f500000203b78a018e9cb801ef7fa4280b00dc0101b0964f1900e9f61f4605747f9f2f057464eb280574459928090f01003ca102000002e5c67fa2c603bf64f6280900db01000073be5f1803a302dc2f46057364f12f010545a12800dbc519090700278b000002028de664f4b703be45ae280b00db014bfc3f18057202c82f1500e90e1f057200048d0411057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280900db01000033c45f180570029e2f1602b90f00e90e0a008f0e3cd33f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f13002d0e02040202886f4600e827bf2f00e818af2801e0000010fd025601180ddb0000005eca27c297000e18ba280c00da141f1a01d0f41f1d039f57582f1400e818b52f04a21187023804be0dff2703a0010008fb00020040b818b8b6057d001192370a00da01000af04f1900e8da1f15055d0f02620101d503039b0e008e14118d3e056d0e892806aa099f28039c010004990002002cd01190b601ec000e94370a00da010006a0145f1300e8081f00e8c0101400e80f05cb05082003960700e80a008e1a0e8f3e000e09a72800dabd1900010000e4038f2401ca860e923001eb0009b4370c00d902da1a3f150114040201ac4f1501cb10050202045f00e70a0a008d0a09ad3f01cb04c52800d9b3000239002e7b01000212a609b286000e04d2280b00d90101a8084f1603850401822c4f180001021f01cb031200e404cb00014f010103bd2600f70100019f0056043a1f00020009c804d08702bc0003c8370900d50100543f1800e26e1f1500e20a1f00120000eb00002b55150a00891003c13f01d3a91900d4411800010201b005ae03c64602aa0001b4370600d30f02671e10201300e00c020402542c147f000d0d00d30600c50e0205020657002e57580055460a00871801af3f00f1491800d2231801a90100202413000efc01b23000c556180a00d00a182f1300dd04020402425f00dd0b0600d0081f00434f502700244d100a0084044f2f015e2b18000f0401460600c82c00000052540073001938170800c4010002064f1400010212021c2c166f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 475 0x160202170250000d051808570f0e170304018701886801d585182501450603d5d29d026f00a2851a0b420500a2b1022202870bd8d93703ac040f0e02bfa2da3f01f501ea81a1440d01c603f0bc800186a0d85396f2bf1d42c6f99501e780ba03d5d2a0b00010038b8b90483001b501179a84965f0db3052805070a060be4475f2e00010f0b5083018430083c811822013206038b8b8b5f01b9f7c2b93901b9ee81c93901b9dbc58f0249140d8302f5c3924f0501b9a71f01b9a81901b905d0f7b26f88b37bb1a0038b8b8ee00010f7c2c6392c01a3d21f2b01ae0f1b83ce44272701690c00093f00147f01803100d47d172001181802f7c2c15f01a7ee81d13901a7dbc5b3390bc004008facef00320f0bcac81f01a79af5e63101a70e018202c9a54096d96001a104cd8fe202f7c2c48b0010ee81de39290191159f89c41a5f2c0001020bca424f23015c0e0b2f019b040102797a5100cc77171e011b1202ee81d95f0197dbc5bb3908e40200899315008c0401879b13160197a1f8a45396f2049a859c02ec82c727e1fb02ff0193b79aae02fa9a9b71016eebd6a602c8ce9b03c9c5b202ee81dc00f00010dbc5c8391d017a0f00de13ab91361903030f191602020bb0405e00010a1c1a1677782f00bc75171b01081002dbc5c35f05e506007c9b11008d060172bf110182f3f7dd3905f9090fe2060182afc4c83e0182f9029fc9f001c2ffef95017d02c1efc602dbc5c682041a02a0ada8481d016d0f015111c4e5c04324017c0f04a4040b963d40046a0a24178700777800755f1a01011002a0ada35f09aa070077c71005b90300778114085e040077b913030b060b017203c2edaa4f02fb030174b9ad9002a0ada67910c401fafad44823016b0ff1e2b01a5f22017b041f00780afc3c301904450f12ca0b171502757626003873111a01011001fafacd5f00a7f3f889390169dd1b06e601007782d72504500809016d05949ac027e1fb5cca806f88b3df0170fcd8da01fafad2770010f3f8963921016601000ea4f3ee067f210001020a2f05db0ae43c3021053b0600033f0a5803016d6b161a00fc01f3f88f4f0a4f030074e714018200016cd382f9014500749a88bd3803016c0f069c04d4b8a223888a01ea819f5396f201ae82d427e1fb36d5bc01f3f8940dfe0efa0001e6abf2571d014e0f01200ce9dbe24121015a081f1281020acc3b4002ad0a1416390f08e66d6e211c01550e021001e6abeb7f016c00006685170331cceead014905380188b287470402bf0f014b039dfff05396f273d5a801e6abf0ed0ec001d38390481c0147a8000bbf84ba0e7f2001570e020ab8375f02a90a13029c0a1f0b63070709001600e71401d3838b5f0067b91b014597f92a0c3c0001b7d1da570174bf1305140b014801b8c9d25396f228cef001d3838eee023c082201440aa3df824f1085041b0e5d0aa4373f1e03cd0c092f03cc6768280d01500f04c301cceebf4702a00600668111029402006695150aeb030066a4ff2303cc0904fb02a9a2c603fc9bc18e014105a1a2822ce0d801cceec4b00e5101bb988e481c0137861f014200200001021a09fa365f1401401a022f013f010ac206013c65151200d61a01bb98875f0010aad79d390130a31b0b0d070130cf100603b6fb1f08650585929c01bb988c89062c01aad7aa480d012c0f012d099fe037110d021b013709fa343f15085e0f013b676829003565161200d11a01aad7a300007f005bad19012bf31b10f857e2ee3801570304de021d012f0496e8da01aad7a887061f019ba5b8480c012a0f011c08a08ce610571702760f0139e0151501391a0202154f0627050057676865371200c21c019ba5b35f0fce0183fdfb48005c040129851206ff1c87fa38090843841f012faff6c2019ba5b6740ebe0183fe884816012807ace4da185f1f016c09c8343f1404c4180202134f098a0008330101360a1200cd180183fe815f0f967fd48d38108773a7f938108759e4d83801071401f9faae6f88b37f012903e2c6800183fe8685000f7fd49a3816012206c198b04f106504180b4909ac343f53012f7fd4933f012f73a88138012f6bcc9738003e00012016db8d34025ef8f92e012fc6b9b67fd4986b000f73a88e380b01200f012105d9a6f4461f012f09922f012f03220f2a65662f012a001100c71873a8874f012f6bcc9f380f2467f1a9380f240fcaa938012f9f13012f08037203a7c5f673a88c7a000f6bccac3815012004f8c69c4f20012ff8332f18046d0e0b2f0dfb05012b61161100c7166bcca54f0df567f1b1380eee60e0c53808e70003cff247012d018af1fa01d2f8fb8805ad0381e4a66bccaa7a0af867f1be38130119010004aaffe06f180127041f0cab08de3332140371161f024d02037104012261151000c01667f1b74f025d020051cd0102340051a91808c40013e8cc470375cd1e011b02d3c5de67f1bc7606bd60e0da380b01170f011a03edd1fe4503fb001a012308c42f1501261c112f039505012f00003261151000c01660e03f0ab1000051b3170117cf1a08a200019cc0a44886ff87070122f3e5b660e0d86f06a4004dc6be470b01160f011903b2db9c105515012e0f0125aa151502490f092d111000140a11003563640061461000b21c4dc6b94f01923dadd73801160a0b8702100040598bc0340248cb18011824d8a44dc6bc6c0685003dade44714011502fcb6d4185f1c0001020896324f16034202020f100d5f002e0000485f60230234011000be123daddd4f024304004fd712023800004fb316003401004fc5150130018bb2f801a9e3a101a4d182488781018fafcd04f001101da0e83dade2610662003af6e4470c01090f07f8c8add806451000010f056807f63239140114160b02020a070202049f0223010325050e00b2103af6dd4f000f36a4bd380047e9002a082708e78237032e01c5b0cc01c5b0c98401087e8cdc3af6e26004090036a4c8470b00fd0f06e29eaed60c441402180f07fd07dc3033140322141f010a060107060e00aa1436a4c34f0041f31a00fbef002a0524679ad837021f02061f0189dbd236a4c67302df080e00fd0f00ad01f699a8145214051e0f005e07c62f3214031c12020b024f041c5d5e00005b590d00ac103488f9005f042929fef73700390200fd9b14041e030043bd000233010a01a9a2ce3488fe79000f29ff84380b00fd0f00f201d393b44216010d0f005e07a82f3117051308052f051103010759150d00ac0e29fefd005f050e2895a3370503020043e1140315000043b6e325010a5cca80018fafcf00020193d0ea29ff820002f202242895b0371000f70101b4dc9a5f1701050a020204078e2f7f140205101f03050811020b030104030c00a60e2895a94f02052385e93800f5871a002300021bcee5560306000185a1842895ae86041d2385f6380b00f20f0101998cfe08421300010f02600406f431150201081f03025b5c24003059150c00a30e2385ef4f011600003c9116003d021bcf894700210400f2a90000024201ff4288e62385f46204151eb79c380b00f20f00e90181aaa010511301000c1f0100da2e1432000d0d00f30600e51217010102062000315b5c59370c00a2141eb7974f03171bcf913800f1cb1a001e020124003c9500003000fea733aebe1eb79a7202db011bcf9e470f00f3016cfed4165f1401fc0f005c06c62e164106000d1c0202174f001e0e0202090202067501010a0c00a40c1bcf974f003f0214003ed31100110100f1b91500230200f1a3f9005195f81eb0a99300f95b81a21bcf9c60000f17e2e0380e00ec010059daa4046f13002f040202040c0206a62e9f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea2498c432e5cd0000004dffc617e2de00f4000f14abce380b00ea0f00974b8ce4301900f9068c2d3f190001021f004e595a00000057640b009d0c14abc74f003d02140039a511003e02110039ad140001002581ec32e5cf00000044818214abcc01f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac412000102060c02040205f22d9f++unpackRounds 32 447 0x60000000202020266eeaa01a4f4a800f0050028021f002804c3aac508e98f828b00280c041805dfeb8907ebcddc840700280f005c02002a0a98d790089890a70cbdf4b001a544ffd63300300ea204040250015f0613003502fa9ae20c829af43bd9f0b3003b06003d0e960506440129001101f4088cf4bd43004c0fcb928a4edcb379d3fba20046801900470c150048070620014a0000490414004a01e6cae24edcb372004a79d3f94edcb360004802848aa040004e07004f06020e8e08060204049701e20aed93994999c57a00510de4c7a803a9b8a101e6cae005c2eb4999c703f00f00520f09d00400540d006b09ae84aa40005401dbe78d43005404b3eec84000580700590e8e093b01c8001a9b0000c207005c0500730de2f9ba40005c90dc9d340161e187f40787dbe471005f3fb9f3e04b00630e880a0602040c0000070204c50458060427006a018d8adc0392e5e98000694999c503bcef8206cfd4ebb0006202d3ed9b0b81e58479e4beb00074d41e0077120df60b4901a1000247040820007d060cc3b7bb5d008a1eeee40ea1f28803faee93b000126e9bf53000125de7b20aa3fdd27000912fa3a730011f039eaeb240008ad41e008d0c1c0367f40e06020410020d040204b000900406e90b00923cc4e21eeee4620093000016cfaac93cc4e05de7b209e7b8f002a4c9f103ee99ae0390b109f502c06baefc018d8ada01a5f4dcb00095d61e0096060a2e0097111402d7061504a40406520e00990300ae09eabf924000b209e1a2a00696d07e007fd299f874b2c56baefc940a009e0f05009f0a020de8125f0161121508bc051000a4010ec40fa4c68f74b2c353a7c30c8dcce0ee001a8feca374b2c56400aa029cf6fd03d5c1978400c993a1aa30027c8eded801bed6c002a4c9f30688c0e009061e3ab0838c4f00bd04020de8135c03af1803020b450812030300c504082f00c90188fffc53a7c37200c900001b038d9ee34300fbcfe68a0cc3a8bc06fbb89174b2c3e101dd0000e1028eded835d6c603d5c1993cc4e007a29aa85bb3c306f300d082c7cc300d00d70f0600db0612020dce176f01d718150afe10000b31165e0503044c0f02ca11a1f8cf4100f083c2d407af8bcc7003730a00e4040120029dd0a84dea9d7700e435d6c605acabb174b2c509bda2e46a919502f000db01918bfb3cc4e0018feca174b2c5048aa98a03f00d00f20f0b00f504020a3f0654ce1b08300653061e098a0119ab0000fc0e10840618010003011604cad0e840011a0689f2b04d01259b12012503e5c8f0058ff2f18700ff0aa4ab880183af9b8400ff0381949943010542828533010604f1b1ae4414010c010035d0c1d66f01130e056d0dce1e37025802182e0ff9000d0e310fed0010011c04128980f3199e888f012206e0b29840001a0382a6f943047a000123030166000461090125000142088ec9d803a6bce98702abb6c884199e86188ba574b2c502b9f7a002d7e3b505f4013406e8dc9e53a7c371de941c0137a61f11013c12060db6225f02a70c13641512060f0612060e081f00f10212014b01a9b78240035d00014a00001b0492bff343001b0006d40ac2e1ae07b3bfb7199e88b0002601fcdec34004eaa6d0a231016a099ee2d2059dde878702cf03016903a0ffc405bc9e998a02fb07e1dcf21dec9502cb9cdbb3014b05bda530012578f784331d015c011f1401610a042f00520db42706410b069f1600000b0c0009020206af09030e0f010c0e139999ed6f88b18e017404e990fa40001a0010b70601740401b70009af0b017200019107edebac4701c00495d8d6470501950a9ed5ec26af8a188ba502cb9cdd0188fffa02c8bdbc04e3dc8f0bff016a01f9e48843013a04e8a0d0431c018d0f018e318c89b0470601970f018e0db42c064e0c034e0000133f0001040e786b140c00010f01360416a9ed8b5396f48e118500019d00001a01e5b5cd4301ae9c828805a2c0bc04e5d6e56f88b1e0002530abe23001babf8fd630019c000375b08ad23505f102d3b9b04701c2c51e07f80be0f5922ce7e76f88b3a40176000d01c30f019f000a244dea9b30019b6cc5c930037dabecb81ccf8d94702901aa011f01ae12131901ad061f00070da23330001408140a570a07133e0600033f2401bc140232e5ce0296d8da9f01d3389e823e01de9f1201de06ba88c407c69fc78601ba07d9a0ba4301e405e6f1d24700270008bf0106380a8a8afa04bdbad28e018b048cdf83400f040105c1fbdc4f01e5f0889e1bfda76001b5c2180cf50395edda453101d62cd4e9c84f2201e20da0363f24040a0f01f5011c01f20f016b08020004b6b2fb018fafcd00000032e5ce059b99a206fe0dd100095101ae82d427e1fb0496faf6b30215058c86ca46010ff30f045307f4a9ca4e0482070e021b0a97a3b84f024d02e9979702e6a9cf83021cc516021cb31e01f64dea9d01929e6008d383c2d431019a0eccf830390211011f2e0218060206020d863f7f021f0021046214022f0d890c0902310d8c0032022c121f0231ed110f450589f09d41025a01dcc8f04500260598fc9c4002390298f5c447026405c0de984707023805dbea9606afe6cc8f02370004bd0a020dae07fee4844f04bebd19070e0c02370680cacc4b02570380a19802939ec38301d704c2c0be02cff5b58401a6030442f0889e08bed66044023228dc98d04f32023d0d80460204140211049f024315042102431704241b0b510e1f09ad05020401a8512804b50f01a50a020005c5e2f7028e00f1c1130956048eab874504daf4ab9a3902570304b205d9e99c4a04e0070e02570f02320004de991a095f0602580d02350004d7080d02570296963f06eeab10022701f2cb88400920b2b0d202e6a9d1700235ed92d8010005c5e3829049024e2586c6b002060a7f32025704020802020ce84e109f095e0410000a131002111c111f04a418022f0470100d2306ee01ab01ac420063a91136086c0c02060405c5e2fb009f00efcb13025aa31805c00002ed819f05f2d3da01fea8bf4096d901f60708ce180b1a06ebb6b84c0709991a091f0b025902c78a884b0707d61907070602590681a3ae02fa9a998e02809aad843401fa00025402818ba203e1a2bf8502290691ca9244023d929edb0195918205c5e380b0000a0589f0d64149024b0f025312120007081136024d1002060cce546f0001013201fd0e0000000b020208050202020001a701a802ff0147a5140001003301a40e0589f0d15f06c0011300e0ab1000f0021500e09310035a0308a8a7efe1320a0254038187f273a3a84096d974fadfdf06c6c51a025503a194a8430225000254aeeb8e3b17025406f2aca05396f24096d9199e8601e0979d02ff022d02d783f444042a99cb820589f0d478002e04dfc1b8453b02348e1f00b921fbbba246023f020467012c0235041f01f50ccc561446027e1c172d02311005060302026f0238a301a40001a1673301900804dfc1b35f0010c4b89b38022ad51b00090000be02e9a0f1440471c9002807022d51fc873f002f0304710e022c03f9b2a001ea819f8e025a74a59f33046e06022d05d1fbea4e02132396a73401e8079cf204dfc1b67305b404c4b8a8473c0221c41f00ad1f83f8de185103180035022a0e1f02cc0cb254144120000d1c022f01f71a0202021557042d0504a79b019c36011799123001830a04c4b8a15f00010300c7dd140214e51b00f0011000c7d1e90235043e0b05021803d5fdf427e1f97f04410a07021605ffa7ee27e1f97f024103043206021704b889a436b0dc0186a0d86f88b30181b3bc04c4b8a607fe0375000004b79fea663c0207dc1f02100612390001020806020ca252168f20000d1c0202174f00271402020f45020500070832000c95019630020993152c016b1404b79fe3006f01b00000baef1601f60103d5d28b006700cad8a58901a4d18478005000002ba9a2c6300601fa07c1c7944096d77f0030070b01fc03c5a5f809ea867f01fb6f88b302ebd6a67001fc03c3e48427e1fb4096d901ffa1ad03d4859604b79fe807f60010f8d0fa393801ec1c95f7820e5f34000102042f009b984e203001ad000702020400017f0056018d018e40006d8b1529015b0c03f8d0f55f00d90000b097170010011400b08afb023100a001001599c102a9a2c803fc9bc1018fafcf0001c5b0cc01c5b0cb005195f8018bb2f801a9e3a101a4d1821bf5002601ace6c440003002c8ce9b40002f049a859c02ec82c727e1fb029fc9f001f9faae02c9a74096d90af30020b5a3e002ebd6a804cbd401ea81a15396f25cca8001a9b78009ea8402fa9a9b03bfa48c03f8d0f80000001bf1000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462310001020a0202020bfe4b8f++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ebc010200020205a1cbce018ffbc009f80018040203f080a86a001d9213001e1a0ea202040000020490002139fbd0310026050027080ea2030651002803b684d801aaa2858314002701e49dd602c1c6e68f0027020000000202020266eeaa01a4f4a803ac94a507d1f8e21ccf8d94010044ffd6e01202060ea20418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ebc01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q6 : Segment.Describes 6 13 1330644130 1417710524 3 (result 6 13 plan6q6).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q6 : Segment.Describes 71 13 1330644130 1417710524 3 (result 71 13 plan71q6).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value6 : ones 6697415 (unionWord (result 6 13 plan6q6).2 (result 71 13 plan71q6).2)=6666680 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual6 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+6))+87))).card=6666680 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=6) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q6 good71q6 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value6
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q7:List Round:=FullCountInput.inputs.zip (unpackRounds 32 194 0x21602020f504100e70a96943f00f3b81301ce0de4883500e70ecdb637008713a4ac38a000e706af2f11e30a96b032001d0bc2dc350e590de4903700870ecdbc38a002b505c22f0cb10206b03111dc0a96d63602b50bc2e437016f0de49638a002b5058fe63f01e8c01300e706b02511d40a96dc3802b50bc2ec38a002b504b3803f00580590823100e7c2e426048306b0bc3702b50a96e438a004830488be3f00f39e1301ce0590a835081605c22708f806b0c239a10c7fbada2f000c88dc2200a104b3c23500e70590270b9905c2f439a001ce02b9c83f0d5abaf6220d5989802600e7b3ca2801ce0590b638a0039b01ed823f00b3b9e4220d52bb9c260d518986280e30b3d229a001ce01c2b43f0e2ded9e220aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f00f2d2130c64edc426047602ba9237008803bbaa38a004747ece2f0569018de631039e01c2f6350a9d01edcc37047102ba9838a000e564a22f09cc7eea2100f28a1700e4c2fe2800e4ed19a1054f44d82f01dfc01203987f8e25054f018e923700e3c38629a0046b3c842f005544f421054d64e42503897f9627046b018e9a38a001c426ee2f00543ca02100e2459a2500e264ec2700877f9e28a0054c17e42f0054278a2108ca3cc625046a45a227054b64f228a000e210bc2f00e2188221001b27b02508bf3cce27008645a828a002a60dc02f00ad10da2100e218a62501c427b827024a3cd428a000e208de2f000b0dde21070810fc2507bc0118ae3600e227c028a0038503fc2f005408fa2101c30e8200014506da118425038318b6285700e20f053e0e2400e202f22f0054049821038109a025045f0e8a270087118c28a000e1601f0054038e2100e004be2500eea81800e00e90289f01c00f00537c1300e003b42500e004c62701bf09ae284700e00f00130a1300050000b3041d012c02181b00e01d1f00531c1100db0001a23403fa03ba2700370000d204ce247300df0f1800010200413f00520100320210002b421100ecaa18035bc2194800de161f0800dc0c1f02d1531b1600010200493f00162311004c00002b2411020e4a17008701b0020054581800d5101f1700d32c02020f02041e7f0900cd0f00ca47191000010f000a2b1201b7011900c12c1300795018006e0138211600bb0a1f1100b52a0202134f00981c0202154200210a1401290035363b00243311060001021f0081090025009a081600e1320228000c14150700910f000a061000010107008824062f006c17021a3500010300751d1e28001b1b1100480d1a00200211000a020024000b1002123400010000090c130058120202044a000105004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 208 0x204120202503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af02ee8fe7b93f04a7dbc58e320109ca1800faf7c2ba3800fa038b8b8c48af00fab59a8d3f03f902a0acf0410109b41800faee81d23800faf7c2c239ad00fa8c07bc9ccb5f02100413530001099415004c02010abc1400faee81da395000fa02022f3802df0f00fac9e8f13e020af7de2300fafafac03602da02010a9c1402da02dbc5c4485000fa04122f1802d156532f1600010f003f8e07dd91d15100f4e6abb83200f4f3f8823602ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060a2f1700ec2d1f4702c4ccedf03f00ecd382d83200ece6abde36114501f3f88a4702c4faface399f07560f01ee00049a01ccee8c42092201d382fe45066b0200fce414075201f3f89248a101d8aad6d43f01d8bb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e64f04aa01aad6f04100ecbb97fa3600eccceeba3801d7d3838c399f02c10f01ebb21000eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f005c0183fdce41065a0300f9a61100fa9e1a00eabb988839a0073e73a7b83f005b7fd3e0310d8f0200f8f412026f0200f9ae14065501aad7a448a000e96bcbd83f019b73a7d631001e7fd42503930000db0183fdfc4400e89ba5b4399f039d0167f0ea4f00e86bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f091b67f1843100f5981700e773a8823700e77fd49638a000e74dc5ea3f01e8a2130bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e74dc68632056a60e0c635065167f1b03707386bcca838a002b53af68e3f00583dad2100e74dc6ac3601ce60e0ce37008867f1b8389f00e70136a3f64f00e73af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488ac3f03b136a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00583488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f005829feca31039c3488ec3500f6be1900e73af6de38a002b52385a03f00582894f63100e729fef03502b53488f43702b536a4c438a002b51eb62f00e72385bc3200e728959c35048329fef837016f3488fa38a004831bcec83f00581eb6e43102b52385e2350027021100f6a213048329ff8038a001ce17e22f0014021bcee44102c3011200f50000e72385ea3801ce2895aa38a001ce14aaf83f005817e2a6310051011100f58a1100e71eb7923700882385f0386400e70f008e02102400e713a3dc3f00f396130051011000f5cc1201830200f692130001001eb7374900e71602020f02041e020213af00c21c0202154200170a14006000181b00e70eccec3f00b113a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00b10ecd8a00015100f59c1500430200f6c21300e717e2dc384700e70f00130a1300050000ba041d0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002800000b13a4a433003800002e0114abca0200547300113811000c141500010000090c00000143000100020002105400060a11000a061000080413010001021a002c4f++unpackRounds 32 291 0x602041202020f02040ca00906e04498e78d4f00180000a219f3b3aa40001810cce49544017aa3228cb1b45300ba0fb5cdf54403100000a20bdafdbc05caaec509baa3a202b08ab401f01d00a20f022d080204350880030800a804ece9c810ddc3c88f00c0080197a318f6c1d253009015fca7a94400a801e49dd601dafee38000a808f6e3e8440800b41e1f00b750132e00ba1402020b02020805069506037c084adfc0c15f00180000c014b2a9aa4000181ae8a3ab4400b40000c01a8dd7f24000d81793bdc94403a500001808a1af9a01aaa2870c89b9d005f5fb9401f000b40000a8058888d4400b00cb0a1f0200ce4416063f01c51c02021102046403c50800de04040402044d8cc9f59e0018019883e64000da0000181d95acdf4400d204c3aac34000d90000f419c0c6fd0a98d7908400170000faa612d0938450de9f8300d103ac94a506f78d92089890a501a4f4a607b1a0f605f00400eb0f00ec011400f00e00e40406023819086103f80a04053b1b00010e00b452c1eeef470200aaaef00bbec6c2700106fb06cf80c61199f58a9a0116f907e696e45a00220000ef28f5dc3800b202b2c0a979d3fb7400fc0000f0d5a6bc3100c50ad7fea661cee2cc840f00f00c122f0600f0041f00f10e02fa03147406130c00f40f00f709d298de4100170ae7b3c179d3fb02fa9ae414eedaec00f40027079ebcab79d3f97400ef00002300002f14fd9cb806f4e79b8400df03c9d6c979d3fb0593a99c01a4f4a801adf9a203a1c9fb09edb6e307ebcdda0ea0f5bc14f41000fb0c1f0a00fe361e2f01011202020d0e0b0c00090208be0e010608042f022704b6f78243039c0f8cf3a647002709fedb8701e6cae206cf80c4c3002300002f17ddbb940c828fab84024ba9f5a53400f00000d707ebcddc06bba1b20ef5cbbfc000100000eb0cd6caf202fa9ae28000fd04d78bf4401001080a1f0d010d1006021e215f0b0358081f0a01170f00c5090d35fab2a235011ce78bae32037608aaa5b64002780ca4c5b049015f07989a8c440b01311098ea8c04da8dc54edcb303a6ddaf08d0dcba04ff01130880c49843120123011f1101280404063f001a1c262018012d0f1d02480385ffdc4f037ec6ce2316d7000141a01d014105c1f5ea410145021401450f8bdfb24999c77a012703a6ddad0a98d78e0590f1e905d6c1d779d3fb0cf8f5ea06d5a2e303a9b8a301e6cae009d6e8ba18f01501170f2001181c2b2f0b04150f031e0000281f08f6b2d82f0132020cb6948651022301012bd416031a020130a80002e8afcc01d1d2cf0793c8bc06c0d8a701e9cd8d000892ada40892ada300000b80bff20385bad41afd6a01080a1f250109041f010afcffe232010ae2ecc23208d70383d19409b2c39884010704d3b79e08d78fdc000177ee9877ee9501f609ad85dbc20685dbc1000005ede3b007f9a8b202f01f00f80f1900f92c1f4d04dfaf952f02ec0bad948c4200fae2ece83601a102010ab41402ec0daac78048ae02ec0195f7be4f00f9dfa92202eb020108b21308c70be2ecf047018b0cb694ba48ae03e51cf62f0505020ac68b410f9e0201080302ec030109b81403e60be2ecf848af0daadec42f00f9cd8b923203e70301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f006309b5f2310abe020109b81301a102010a961400920adfaaa248ae01f401bcc03f05dc08c6eaba4200fa010109030abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f00faf3d32205dc01110109e01308ca02010a9a1404e209cd8bc848ae01f402b0a3874f006307cbf1cc4105dc0301090105dc03010ae81401f409b5f3a248ae01f402e6a4834f00fafff1a23203e8020109f21200faf3d32805dc08c6eaee49ae03e80388f3df4f00fac9f0a63201f4fff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f006306a7a0ca410213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f00faf5ab883202ee010109f01307d002010ad21404e206fff1d848af01f4a6a48d3f00fac5e2c832005b01110109ae1200fa02010af814009206c9f0da48af01f4d0d3a93f00630589f09c4103e8030109ee1100faf5abb63801f406a7a0fe489d04e20f00faebdcbb3e00fadfc1803200fa010109c21301a102010af614009205f5abbc48ae01f404f8f4f94f00fac4b7ee3200fadfc1a63600fa0589f0ca4701f405c5e2fc48ae03e805b7c3e94f006304b79fb04101f4010109941300300211010aac1403e80589f0d248ae00fa05dac2c14f00faf8d0c032020301120109d611010a9c1a00fadfc1b4396d00fa0c002f00f9082101f4a589d33f006303d5d1e841005b01100109e61301a102010ade1400010004c4b8a2575000fa041202020f02041e020213bf00d41c0202154200e405006900181b00fa011f00fab8d29b3100be038b8ad84100010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0f00160a1400050000cc041d000100010200461900010f003f8e06c293835100160202f7c28e000170000f8b8afc34003100000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f300113811000c141500010000090c0000014300010002003400060a14000a061000080413010001021a002d4f++unpackRounds 32 130 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a612020190030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f010e0100c9048afbc80ff7ffc48404002b061f038f0412002da7fdbf15aaf8cc1eb5aba100ae95b4120206018a040402a803080412007101003f15fde1fa1ea2a3be1387c4b000380900390e7c0506020260003c0614003e1990b3be1cb7cfba84003e03f8c2b64000460900487c0623045a00009504004a040056e5cf862fe2b3f201fae6ed01cfde9900f100420ad5d982400a004a041f004b020407022c86deff51001400004c2bcdfec2058db8b105d7a8dac000440000500d00510c13005208060204025000520e001809fa84b640005209a1ede105a6848804dc93dfc0004a0eea8eb240090052060204044f00a536ba9bb94a00180000522abcafea0c88cebd0191ced8029f82ac01f00046001600520f01620500540ce0e5921ce4ecba840054018584c944003c11d0ef8e400058521d005976092400b406005a079dd1ac22a880a08e005a06c89834004203b0d18613e3b1ee810e010e061f005a39dea2af4c001800005a23eee6d401d5928304b5d5ce088efee301f0004e0016005a021f02070b00b605d6eaf81cffbdec85005a0bdaa0d54400420292c2df1aedac88800b005a08020204000001028f00bd0417005c01e1b7e020f4f18484005b0fcfd3ed44004403d9a99320a9c5d480005f541e0060700a0602040a00000304010200d501543da9c4a14700172fecba22a6bcaa01cef4f20880f7c011819f9304f0005700006324a59df201aba6a0800067381e0068125e0b0602040c020007080304d6006c040628006f0000172fecba3000709a96e40ca183fe15a1abd1b10068cedcab31007002b4c5c905cbb2de8001007c1c1f007f085e0c0602040e02020b02020ad60117040441c9d0df6e00180000861abb8d30014b07d685cb450092fe22b9d6fe530095000086aaa28501fac9fa04fb8aeab103008d0f008f0a520f3b00910600930402043e00950b94b1e413cbeb8e8700ada60395e8fe1bcab4929b007d0000a100009955d5d4300e009e011f00a006020802025011088b00120814000100140001024498e78d5e00180683ffe818dc9d8a8000180fb5cdf501a4f4a601e49dd81cfbffb801aaa2870c89b9d00aa59bf901a4f4a80395e8fc0481e9fa05caaec509baa3a202b08ab461cee2cc0009b0948d09b094e232f4000a013800000001000000001e12c000060a02020402060202025013b4++unpackRounds 4 4 0x20406b1c78e61cee3f201a4010400040204f386b606f0001c01a61401900264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020190030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q7:List Round:=FullCountInput.inputs.zip (unpackRounds 32 308 0x1602021702500f00f910072f04c00e0b009d0c13a4ab4f03dc0ecdb53818f60de48538002a27a39832e5cf0000003b98a413a4b000f802f60ecdc2380f00e531e5dc3f1404bb041f104505da2d301b03c857582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380e00e327cef43f1804ba05c62f1502d60c1f01e4001600f20402180de4956f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f081100e3219eae164f1605ae0205b23f1c02d60f05aa070b00980a0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080f00e301001bdbba5f1800f2058a2f1502d60e020502065f04bc0600f20b00980a0a96e34e1722b0bb2900e3e31a03ca030036830201001b9a8a0a96e8a309880006b0c8470b00e301000016cb806f180b3b04f02f160b3a0f00f20e0a00980c06b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d40000001297ac0a8f13002d101f00f2d8104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2c41f4610930590b53f0dedb3cb2900e388fd290fac03baf90000021187f80590bac8000fb3d6290d00e3010ad2ee4f180fa204aa2f1603c80f0fa10c0e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e50000020eb1da04b3d4b10deb048992380d00e3010898d24f1800f204982f460f9104898d3f124ebba32900e3891a02c7ed9f0000020bebdc048990b90de003bbb0380d00e30106aafc4f180f8003fe2f1a04ae0f05990500f20c00980a03bba94e0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380b00e301000004e7f46f180f6b03d42f160b000f00f20e0a00980e02ba974f0ccaedcd2900e3f51a057d018de5381060f8c202ba4002cd01edd8390800e20f02a003d9d832140f460e1f00f0be104700f0edd32f00f0c2ff2900f0018e8900480f0d7ee900000005bdc801edd6b7000fc38a290900e0a21f008fdab6201900eeac1f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380c00de01f5c03f1800ec03922f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280c00dc01b0943f1900e9f81f4605747f9f2f057464eb280574459928090f01003ca100020002e5c67fa2c603bf64f6280a00db010073be4f1803a302de2f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280b00db014bfc3f18057202b82f1a00e90f048d0411057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280700db0f028f33c421180570029e2f1608160f00e90e0a008f103cd33f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f13002d0c020402028a6f4600e827bf2f00e818af2801e0000010fd025601180ddb0000005eca27c297000e18ba280c00da141f1a01d0f61f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000240b818b8b6057d001192370b00da010af03f1900e8dc1f15055d0e050202045f01d503039b0e008e16118d3e056d0e892806aa099f28039c0004990000022cd01190a701ec000e94370b00da0106a0144f1300e8061f01cfc2101e03950f00e455150a008e0a0e8f3f000e09a72800dabd1900010000e4038f0200011f880e929401eb0009b4370900d90f046cda1a2016038f12019c3f1601cb0f00e70e0a008d0a09ad3f01cb04c52800d9b3000239002e7d16051da609b230000e04d2280900d90f00a4a808201603850201822c4f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f00000209c804d08702bc0003c8370a00d501542f1800e2701f1500e20a1f00120000eb00002b55150a00891203c13f01d3a91900d4411802c20400ce05ae03c64402aa0001b4370700d30100001e105f1300e00a020402562c147f000d0d00d30600c5060236051000dc57580055470a00871a01af3f00f1491800d2231801a90100202413000efc01b23000c556180a00d00a182f140001020402444f00dd0b0600d0081f00434f502700244d100a0084024f2f015e2b18000f0401460600c82c00000052540073001938170700c40f013f0610130001021202041a2c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 475 0x160202170250000d052008650c002f0b61018701884001d385182501430603d5d29d026f00a0851a0b570500a0b102220289029dc9ec4703b0040d0e14059a81b44f01f75396f2340d01c805e5e58c5396f27f1d53c6f995300187d688ee03d5d2a0700010038b8b90482f01b90100179a84966f0dc70a230dba06020be4475f2e00010f0cab830184300850811822013608038b8b8b5f01bdf7c2b93901bdee81c93901bddbc58f01c5b0ce79140d9304d889d44f0501bdd91f01bd991a01bd07baf8d46f88b37bb1a0038b8b8ee00010f7c2c6392c01a7d21f2a01b20f0512d0442826016d0e000b3f00157f01803200d87d17210cba02f7c2c14f01abee81d13901abdbc5b3390bd0040093acef2201ab000f0bd6bf1f01ab04fdbca84001ab0b018502c9a74096d76001a5a106b7918402f7c2c49e0010ee81de39290195159f89c41a5f2c0001020bca424f220160100d2f019f06030202797a6100d077171e011f1202ee81d95f019bdbc5bb3908f102008d9315009004018b9b1319019b84bee6049a859c02ec82c7bf0197f001b79aae02fa9a9b920171ebd6a602c8ce9b70018e05b3c6d402ee81dc800010dbc5c8391d017e0f017013ab9136030b002300400f04500bb0403200010a1c1a1877782f00c075171b010c1002dbc5c35f05ef0600809b110091060176bf110186f3f7dd3904074a841f010186928b8a3f0186029fc9f201c2ffef83018104abf0e802dbc5c686042102a0ada8481d01710f015511c4e5c0432301800f04ab04020b963d5004700a24178500777800755f1a01051002a0ada35f09a707007bc71005be03007b8114166e04007bb913030e080c017605a5b3ec4f030103017803a3aeb202a0ada68910bc01fafad44823016e0ff1e2b01a5f21017e041f00780afc3c31210446141f16060412004075762209b1021a01040e01fafacd5f00aaf3f88939016cdd1b14f201007a82d725044e0b09016c06b1e9905cca806f88b3af01724ed68601fafad27a0010f3f8963921016501000ea4f3ee6f12810b1918ae0ae23c3f2105340600033f0a4f03016c6b161900fb0c01f3f88f5f0a46030073e714018100016bd382f9350337000ac8c447016b0b06069405fe9bc423888a01ea81a15396f401ae82d427e1fb36d5bc01f3f8940dff0eef0001e6abf2571d014d0f011e0ce9dbe241210159061f12760ace3b3102ab0a14162d0f08de6d6e211c01540c021201e6abeb7f016b0000658517032bcceead0149052f1c9efa370102bd0f01014b04c7e3925396f273d5a801e6abf0ef0eb501d38390481c0146a8000bbf84ba0e7f2001560c020aba375f02a40a1302970a1f0b5a0706a9001600e61601d3838b5f0066b91b0144971a064e000d5403e0f4a0450172010c2c0e0146a7d2865396f228cef001d3838ede0238082201400aa3df82145f20014e06020aa6375f1d03c70e0b2f03c604014865151300d2160401cceebf6f02990600628111028d02006295150c0400002a8b4603c70604f602a9a2c603fc9bc18e013e05a1a2822ce0d801cceec4b10e4f01bb988e481c0134861f013f00200001021809fc365f14013d1a022f013c010abd06013965151200d31a01bb98875f0010aad79d39012da31b113032e7d7380303b4fb1f08620585929c01bb988c8a062b01aad7aa480d012d0f012e099fe037110a021b013809fa343f15085d0f013c676829003565161200d21a01aad7a300007f005cad19012cf31b10f502d1dd9c4801570104ddfa1e012f02f297d801aad7a888061d019ba5b8480c012a0f011c08a08ce610571902760f039ee0131501391a0202154f0001010ba16768653b1200cf1a019ba5b35f0fca0183fdfb48005c040129851206fd73a7d538028006012fb01e012ffb0382efbe019ba5b6920eba0183fe884816012807ace4da185f1e016c0409c6344f1404c2180202130202120f8f035d0101360a1200cd180183fe815f0f927fd48d38108373a7f93810836bcbf33805f001f9faae6f88b37c0129029d95b40183fe8689000f7fd49a380b01210f010406c198b047106104170b490209ac344f53012e7fd4933f012e73a88138012e6bcc9738003d00011f74d724025df91c012ef5a3be7fd4986e000f73a88e380b011f0f012105d9a6f4461f012e09922f012e03220f2765662f0129001100c61873a8874f012e6bcc9f380f2167f1a9380f217be8ce38012f8413012f090257d6affe73a88c69000f6bccac3815012004f8c69c4f20012ff8332f17046b100d2f0df906012b61161100c7166bcca54f0df367f1b1380eec60e0c53808e900018f82ea57012d018af1fa01d2f8fb8405b202b0ceae6bccaa7d0af667f1be38130119010004aaffe06f170127041f0caa08de333314036f161f024c0205a804012261151000c01667f1b74f025c020051cd0102340051a91808c400019f9bc45703750c011a0282afe667f1bc7806bf60e0da380b01160f011903edd1fe4503fd001a012208c42f1501251c112f04aa05012e00003261151000bf1660e03f0aaf000050b3170116cf1a08a00054b9a2018fafcd870601214f94b460e0d86f06a5004dc6be470b01150f011803b2db9c451408870f065c08aa2615024c0f092c1110027302003563640061461000be164dc6b94f01953dadd7380115cf1a05630114004f8f11024f0015011a6cdfa64dc6bc6e0685003dade44714011902fcb6d4185f1b000102080890325f1403461402020f100d6f03435f60280238011000c2123daddd4f0247040053d712023c000053b3160038010053c55195f8018bb2f801a9e3a101a4d18248878104f501150210011501e2d1b43dade274065e003af6e4470c01090f07f4c8add806450f00010f056507f6323a140114160b2f032804120223010325050e00b2123af6dd4f000f36a4bd380047e9002a082308e782370223c5b0cc01c5b0cb7501087e8cdc3af6e26004070036a4c8471000fd0100029eaed60c7f1402160f07f907de30331603200f0109081100325d180e00aa1636a4c34f0041f31a00fbef002a0520679ad837021c03051d0189dbd236a4c67202dd080f00fd0f0319f699a8144214010c0f005d07c82f3214031812020b024f04185d5e00005b590d00ac103488f9005f042529fef73700390200fd9b14041a030043bd13031800010801a9a2ce3488fe77000f29ff84380b00fb0f00f001d393b44215010b0f005e07a82f321604e00a072f050d04010559150d00aa0e29fefd005f050a2895a33704ff020041e114001900004032df941eb0a95cca80018fafcfd402f893d0ea29ff82007002222895b0371000f50101b4dc9a5f1601030a1f025d078e2f301e02030f00ff0301020e04032895a93e02032385e93800f3871a0021000235c792560307cf0200000185a1842895aeb1041d2385f6380b00f20f00d401998cfe0802611903fcf41f150201081f03025b5c24003059150c00a3102385ef4f011600003c9116003d021bcf894700210400f2a9120101fa1eb0a94288e62385f4a104151eb79c380e00f201000181aaa0107f1301000a1f0100dc2e1432000d0d00f30600e51217010102062000315b5c59370c00a2161eb7974f03171bcf913800f1cb1a001e020124003c9500003000fe33aec01eb79a6302db011bcf9e471000f36cfed2164f140105020402020406c82e169f06000d1c0202174f001e0e0202090202067501010a0c00a40e1bcf974f003f0214003ed31100110100f1b91500230200f1a3f9005195f81eb0a99300f95b81a21bcf9c60000f17e2e0380e00ec010059daa4046f0001001500f706a82e3f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea2498c432e5cd0000004dffc617e2de00f4000f14abce380b00ea0f00974b8ce4301900f9068e2d3f190001021f004e595a00000057640b009d0e14abc74f003d02140039a511003e02110039ad140001002581ec32e5cf00000044818214abcc01f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac412000102040c02040205f42d9f++unpackRounds 32 451 0x60000000202020266eeaa01a4f4a600f0050028021f002804c3aac308e98f828b0028061c00c405dfeb8907ebcdda830700280f005c02002a0a98d78e089890a50cbdf4b001a544ffd633006d0ea404040250015f0613003502fa9ae40c829af23bd9f2b3003b3fb9f3de46003d0e980506400aaa0201f4088cf4bd43004c0fcb92884edcb179d3fba200460a00470c150048070620014a0000490414004a0200114edcb130004a79d3fb4edcb101e6cae002848aa0e0004e08004f06020e9008060204049601e20aed93994999c77a00510de4c7a803a9b8a301e6cae205c2eb4999c703f01000520f184303005409006bf609ae84aa53005401dbe78d43003d04b3eec84000580800590e90093a1148001004b60a005c010073990de2f9ba53005c90dc9d340161e187f40787dbe471005f3fb9f3e04b00630e8a0a0602040c00000702040200e5068907006a0000170392e5e74000694999c703bcef8406cfd4ebb0010502d3ed9b0b81e58479e4beb00074d41e0077120df80b065901a800007a050113060cc3b7bb5900161eeee60ea1f28803faee95b000126e9bf53000125de7b20aa3fdd0018d8adc2fa3a7e000629eaeb231008ad6012e008d0c0204020df60e0602040ebb01ce041005058f041f00923cc4e01eeee6600093000016cfaac93cc4e05de7b29500930000a4b00390b14302bf6baefc018d8ada01a5f4dcb00200960f0500970dea11084f04ff001c06540e009a0000af8c09eabf925200af09e7b8f04e0083d299f874b2c56baefc9413009e0f009f0a1e00a0121000a003020205460247001005ba080fa4c68f74b2c553a7c10c8dcce000fe00160301b1c51200aa0aa6b1be4000bfe20193a142009f0000aa01bed6c002a4c9f303ee99ae029aa7a201f00800b63ab0838c4f00bd0b01a2e8132000c11402020b4508120200c50d0265041500c900001653a7c13000c9000017038d9ee34300f9cfe68a3100c80000e2a26a91954205698eded835d6c603d5c1993cc4e005ebcbee01b6ceba5bb3c53cc4e20182c7cc10f10e00d9011f0500dd12020dd0175f01d91a1501d312000d02025016590402044d041f01b511a1f8cf4100f283c2d607af8bcc7003740a00e605c7f0aa400121029dd03401000000e535d6c605acabb17000fd06999aae4300db01918bfb3cc4e0018feca374b2c3e000e3001100f20f0800f50f065601034fce1b08310651061e098c041003560000fc0e107c0618010083c2d604cad0e874011602e3b5c64d00eb03012503e5c8f0058ff2f1830240fffca83900ff0381949943010542828533010601d0b1ea4814010c010035d0c1d66f0301130f09480dce1e33011702122e0ff2000d0e300260000f011c080404128980f37f0e9bd906e0b2985200160382a6f9430e8583c2d40586c39470046109012500014101c78daa4b011601b6c884199e86188ba574b2c502b9f7a002d7e3b506f3013704011503c7dcda53a7c371de901c0136a61f11013b10060db8225f01400b0c701513060e0612060d061f00f00412014a000017929ed93101490000170492bff34300170006d20001480000259a01fcdec352016703a6d0a240016a07002b3093f330013e26af8a33016b03a0ffc405bc9e998702fc04b198be03b0c4b41dec95b30149fc05bda543012278f784331e015e011f13016308042f00510db627310c0168161f128a000d8604120704c80f010e0e139999ed5e09d986a0da04e990fa7000160410b0020176038fa1f64000260009ac07017300019204f08cfe4b016495d8d63509019607c4e3de188ba502cb9cdd0188fffa02c8bdbc04e3dc914dea9b0bff016a01f9e48840013901e7ffb8471c018a0f018b318c89b0470601940f018b0db42c064e0c034c0001113f07c20501076b130b00010f0133040216a9ed8b5396f20186a0dade019a00001501e5b5cd4303879c82883ce9d6600025a830abe24201b9bf8fd630019b0003d69dd4de3901efd3b9b03401c10703a8821b002f06f1ccec4015278cdf833000270201c20e037912e3bd4dea9d01f088a06cc5c9199e8643a89e68c49a1ccf8d940bf82901ab011f01af12131801ae061f001b0a0d9a334013b405100a510c1f113905112401be080e0032e5d00296d8daaf01d03ce92e13cbf41301df06ba88c407c69fc78301ba0787f7984701ba05e6f1d24300270008b80506350bdbefa64e0168048cdf83400031000f03fe0288bb984f01b51bfda73001b6c2ea2801560001d903fbfcbc433101d82cd4e9c84f2101e4080d9a364f250408081f0130021900010f016d02000204b6b2fb7e021c02000032e5ce02d2cb86a00024f401ae82d427e1fb0496faf6c20214a4fbf83b020ff10f045007a380a84e047e060f02180f01f200024804046e88120217ad170217a61e01f1000697199e880183c2d4700195668ee174dbda6039020d011f2d021406020602080d803f8f021b0021045c140204010d020e0b020a00000708ef320476121f022eed1104840103c4bfd150025701dcc8f04100230598fc9c40023606b2fae048002c05c0de98430a02370bb8b9f04f02370207120e0daf06ebb6b84e04b9ab1a070d0b023602c78a88199e860380a19802939ec501ffa1ab04fb01d804c2c0be02cff5b58001a70301ebf0889e02e9979702f1d5eeb044023028dc98d04f32023b0d80460204126f0241151e1c0b510c1f006002042104a8012704af0f01a208010205c5e2f501029e00eec11209500382f88f4504d4f4ab9a3502540704ac08a9e7cc4904dc070e02550f02300004dab119095f07025487ffb43d04d7080d025303f897fc01a9b78201f2cb88cf0925b2b0d202e6a9d1199e866d82d202809086000105c5e38208f049024b2586c6b04f0006003002540402080202040ce64e0eaf0960041e020213020470000c15132406ec100d02024f091c0001ab01ac510063a91038063e060405c5e2fb00008f00eccb120257a31805bd000385d2ba01fea8bf960283000708c91b0b1e02cccb9a4c070a9f1a09220a02570d86c63b070b9f19070b060259fd9f8e6f88b16e022b9aad843106ae03025802818ba203e1a2bf82025403bac69e48023d929edb0195918205c5e380b000090589f0d64148024b8e1f0253101200060a1136024d0e02060cd0546f0001003301fd0e0000000b020208050202020001a701a802ff0147a5143108210f01f489f0d13406c5011300e0ab1000f0021500e09310035a00012300e0b112060254038187f273a3a84096d9af02559d9fc03106cbf919025503a194a8400224000254048db8884e16025406ede0ca5396f44096d9199e8601e0979d02ff069dd783f43501fb99cb820589f0d478002e04dfc1b84546023421fbbba24f023f01046d022e02350f01f40cce561445027f00000d042d02311005063f06730004e0a301a40001a1663301900a04dfc1b35f0010c4b89b38022ad51b0453011400d0c112025c02150672090230c09e983e002f0004760a06022f04d7ff9a5396f47f025e03047309023105cdb0964e02142396a73401e8079cf204dfc1b67305ba04c4b8a8473c0226c41f00ae1f83f8de1851004d003502300c1f02d00cb454144120000d1c022f01fc1a02020215570433090a2302a89b019c36011c991231018804c4b8a14f00010300ccdd140219e51b00f5011000ccd1e95195fa5504420c05021a04f3ccc4029fc9f28f04430a07021808c3c8ba4096d77f024200043207021804b889a474a59f01aad5fc0186a0d86f88b30181b3bc04c4b8a60bfd0376000004b79fea663c0208dc1f02110612390001020606020ca452168f20000d1c0202174f00271402020f4502060009020841000c95019630007293152c016c1404b79fe3000001029f00bbef1701f70103d5d28b5700010001b3d48701f9fab097002ca9a2c603fc9bc1700601fc08ab93dc4f003002c8ce9b470a01fc03d1d9a402fa9a996f88b302ebd6a604cbd403ff01cd03c3e48427e1fb4096d901ffa1ade301f002aace9604b79fe8800010f8d0fa393801ea1c95f7820e5f33000102042f0044984e212e01a80c00090202060003029f0056018d018e40006d8b152901590c03f8d0f55f00d70000ae97170010011400ae8afb0231009e01000294898403fc9bbf018fafcf0001c5b0cc01c5b0cb005195f8018bb2f801a9e3a101a4d18218f500256f88b30587c59e02c8ce99b0002e049a859c02ec82c727e1fb029fc9f001f9faae02c9a74096d90af3001f079082ba04cbd601ea81a15396f25cca8001a9b78009ea8402fa9a9b6f88b304aeacc003f8d0f80000001bf3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc1462300001020a020202020bfe4b9f++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ebe010200020205a1cbce018ffbc009f80018040203f080a86a001d9213001e1a0ea402040000020490002139fbd0310026040027080ea4030652002803b684d801aaa2878314002701e49dd802c1c6e68f0027020000000202020266eeaa01a4f4a603ac94a307d1f8e21ccf8d94000144ffd6e01202060ea40418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ebe01df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q7 : Segment.Describes 6 13 1330644130 1417710524 4 (result 6 13 plan6q7).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q7 : Segment.Describes 71 13 1330644130 1417710524 4 (result 71 13 plan71q7).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value7 : ones 6697415 (unionWord (result 6 13 plan6q7).2 (result 71 13 plan71q7).2)=6648610 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual7 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+7))+87))).card=6648610 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=7) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q7 good71q7 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value7
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q8:List Round:=FullCountInput.inputs.zip (unpackRounds 32 196 0x218020f02504100e70a96943f00f3b81316450100f5881200e70ecdb637008713a4ac38a000e706aff23f00f3b213001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f00f3901301ebd61700e70bc2e437016f0de49638a002b5058fe63f1728c2c02201eb0711d40a96dc3802b50bc2ec38a002b504b3803f00f3841300e7c2e426048306b0bc3702b50a96e438a004830488be3f00e7b39e2201eba81700e7c21808f806b0c239a10c7fbada2f01980488dc31048204b3c23500e70590270b9905c2f439a001ce02b9c83f0f32f81301eb801700e7b3ca2801ce0590b638a0039b01ed2f081102b9e63201eb9c170d518986280e30b3d229a001ce01c2b43f00f3a0130aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f001501c2d2310189edc426047602ba9237008803bbaa38a004747ece2f00e6018de63101ca01c2f63502ad01edcc37047102ba9838a000e5641f0aab027eea3100f28a1700e4c2fe2800e4ed19a1054f44d82f00af64c02103987f8e25054f018e923700e3c38629a0046b3c842f000744f62101e0e41603897f9627046b018e9a38a001c426ee2f01dca21200e2459a2500e264ec2700877f9e28a0054c17e42f00ed8c1208ca3cc625046a45a227054b64f228a000e210bc2f00e2188221001b27b02508bf3cce27008645a828a002a60dc02f00ad10da2100e218a62501c427b827024a3cd428a000e208de2f00ad0dde2106fc10fc2507bf0118ae3600e227c028a00385031f000708fc2201de821602a3118427038318b6284802a3181f0d053e0f2400e202f22f00ec9a12038109a025045f0e8a270087118c28a000e1601f00eb9012000b04be2500eea81800e00e90289e01c00f01037e1401dab41600e004c62701bf09ae284700e00f000a0a1200050000b3041e012c02181b00e01d1f00061e1100eca2000136035a03ba003502800104ce367300df0f1800010200413f00520100320210002b421100ecaa180360c2194700de09180204115f00dc04152000dc04172400190c1402d6531b1600010200493f00112311004c00002b241102134a17008701b0020054581800d5121f1700d32c020f0204061a7f1400ce494a473f100001021f014c2b11000c00013c0600c42c13007a5018006f0138211100bf0f00060a02201100ba2a1402134f009c1c02153300230a15012d000035364b0025331106000102312f0083090025009c081600e332023638000c14150700920c020402065f00010207008825062f006c17021a3500010300751d1e28001b1b1100470d1a00200211000a020024000b1002123400010000090c1300581202043a000106004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 211 0x20414020f503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af02ee8fe7b93f0016dbc590320109ca1800faf7c2ba3800fa038b8b8c48af00fab59a8d3f0b3b02a0acf0410109b41800faee81d23800faf7c2c239ad00fa8c07bc9ccb5f00fafafa2213530001099415004c02010abc1400faee81da395000fa02042f3802df0f00fac9e8f13e002d01f3f7de41020dc01801ee02010a9c1402da02dbc5c4484f00fa0204143f1802d156532f1600010f003f8e07dd91d15101010403d4010103821402ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060c2f1700ec2d1f46049c01ccedf04f00f9da1401f7de1800ecf3f88a3802c4faface399f07560f01eeb81001f48e1401f782fe27066b0200fce414075201f3f89248a0091f01aad6d44f01d8bb97d43203adcceeb23600ecd383863801d8e6abec39a00a01019ba4e64f04aa01aad6f04100ecbb97fa3600eccceeba3801d7d3838c399f02c10f01ebb21000eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f005c0183fdce41065a0300f9a61100fa9e1a00eabb988839a0065773a7b83f00f6d3e2220d8f0200f8f412026f0200f9ae14065501aad7a448a000e96bcbd63f019b73a7d631001e7fd486350028021100f8fdfc2300e89ba5b439a0065267f0e83f00e86bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f003c0267f1844000f5981700e773a8823700e77fd49638a000e74dc5ea3f00b160e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad8e3f01e8881301ebc617065167f1b03707386bcca8389f02b5013af68e4f00583dad2100e74dc6ac3601ce60e0ce37008867f1b838a002b536a3f43f00e73af6aa3100e73dadd03500f6b41900e760e0d4389f01ce013488ac4f03b136a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00583488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00f3cc13039c3488ec3500f6be1900e73af6de38a002b52385a03f00f3941203940100f5f01302b53488f43702b536a4c438a002b51eb6c83f00f3be1301eb9c1700e729fef837016f3488fa38a004831bcec83f01e8b6e62201ebe217039c2895a237048329ff8038a001ce17e22f0014021bcee44102c3011200f50000e72385ea3801ce2895aa38a001ce14aaf83f00f3a8130051011100f58a1100e71eb7923700882385f0384700e709180204115f00e704152000e7041724001704008e02102400e713a3dc3f001514ab9631001a17e2cc3501830200f692130001001eb7374900e718020f0204061a02139f00c21c02153300180a15006000181b00e70eccec3f00b113a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00b10ecd8a00015100f59c1500430200f6c21300e717e2dc384700e70f000a0a1200050000ba041e0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002800000b13a4a433003800002e0114abca0200547300113811000c141500010000090c00000143000100020002125400060a10000a061000080413020001021a002c4f++unpackRounds 32 288 0x1009041402020f040608a00906e74498e78d4f00140000a218c991a24000d20400180000a207f4ecce18eda2e08000ba0fb5cdf54002160000a20bdafdbc05caaec509baa3a20dfdcde710add89c05f01d00a20f022e08020603045405077a081f00a804ece9c81282b7ee8400c0a501a183931bbcb98e9b009015fca7a940007ce49dd801dafee37100a810cce49519c3c7fe840800b41e1f00b74e13103e0281020f040610040109020a0708c000ba01020293024adfc0c15f00140000c015d79dd04000f00400180000c003caf8ee17e7d3ac8000d81793bdc94001a90000c008a1af9a01aaa2870c89b9d014a1c9f71bbcb9b205f000c00287a0800380e8d4800a00cc011f0200cf123416044f02b818042402b80a05063103c90300df0404040204024d8cc9f5ae0014019883e613aa949c8001fd95acdf3100180000400000da1eaeace04000f5c0c6fd3100d2ac94a33100fc12d093841ae8a3ab228392e603ac94a506f78d92089890a509f400e004c3aac5400800ec0f00ed011300f10e00eb040602063419067103fe041c06633b1800010d01a552c1eeef480343aaaef00897e992700107c405a8e9f9139c81d69a011707e696e64700230000f019eecfaf16f0e7dc8800b202b2c0a979d3fb7000fc0000f0d5a6be3100c5019ccd950bf4cbbc61cee2ccc40f00f00c122f0500f0041f00f10101f402132600110c12031405060304430a01fc081f1824abbbae3200170ae7b3c179d3fb70014f01f4f2fe0fd38ac080013779d3fb3400f000002300002f14fd9cb81db7c6c5139c81fac400e003c9d6c979d3fb0593a99c01a4f4a601adf9a403a1c9fb09edb6e30cf000e104f1b2f71392a8b4801000fd0c1f0a0100341e2f046e14020d0e0b0c0009020803be034d000b010b041f010d04b6f7824303ae01020e939faa65002809fedb87400028cf80c631011e8e17ddbb9422c4eed515c98baed7011da9f5a53100f30000da07ebcdda06bba1b40ef5cbbfc000ee8e079ebcab13f5879e02fa9ae2d300da04d78bf44010010b0a1f0c0110040c060220216f0104810f036a081609011a0f00c80a025503fab2a244011fe78bae00010008aaa5b8a20288118dbab04d01664999c7340c013816ee8cf004da8dc74edcb1bf011208d0dcba4001160880c4984313012a011f11012f04062f00071e26200b013402002f210258041f0c3785ffdc3300fc0daac6ce00016103014bd01f014b05c1f5ea40014fa618014f19c385de4a013003a6ddaf0a98d7900590f1e905d6c1d779d3fb0cf8f5ea06d5a2e303a9b8a301e6cae007989a8c02beceae1cf01501200f1f0121041a2b3f18042c0f190124041f090db2d89832025688140001000139f200013a013ec412013ed802e8afcc01d1d2d10793c8be06c0d8a701e9cd8d000892ada40892ada300000b80bff20b80bff30e85fac81dfd1f01140f1901152c1f4d0210fcffe23f0123c41408e30383d1940383d1930cb694acc3011004d3b79e04d3b79d0daac6fa0077ee9477ee9304f508ad85dbc20685dbc1000005ede3b005ede3af0de78be006f0af04dfaf95c43f01070402f9010109e81401a102010ab41402ec0daac78048ae02ec0195f7be4f0106a9f0230211b21800f9e2ecf038018b0cb694ba48ae03e51cf6e83f020e8bea2302110802ec030109b81403e60be2ecf848af0daadec42f0106941403e70301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f0107f2130abe010109b81401a102010a961400920adfaaa248ae01f401bcc0e14f0107bc140213080abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f0210ca140213e01803e802010a9a1404e209cd8bc848ae01f402b0a3874f006307cbf1cc4105dc0301090105dc03010ae81401f409b5f338ae0abe8e02e6a4835f0107a41403e8020109f21200faf3d32805dc08c6eaee49ae03e80388f3df4f0107a81400fafff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0107cc140213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f02108a140213f01803e802010ad21404e206fff1d848af01f4a6a48d3f006305c5e2c841005b01110109ae1200fa02010af814009206c9f0da48af01f4d0d3a93f01079e1403e8030109ee1100faf5abb63801f406a7a0fe48ad04e28e04ebdcbb5f01078214001f89f0c23601a102010af614009205f5abbc48ae01f404f8f4f94f0107b7f0230213a61800fa0589f0ca4701f405c5e2fc48ae03e805b7c3e94f0210b2140109941802ee02010aac1403e80589f0d248ae00fa05dac2c14f0107c214020301120109d611010a9c1a00fadfc1b4394f00fa0904140204116f00fa04152000fa04172400170c002400f9082101f4a589d33f0107d1ea2300faf8d0e63601a102010ade1400010004c4b8a2575000fa0414020f0204061a0213af00d41c02153300180a15006900181f00fa8c06b8d29b5f00be038b8ad84100010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0f00120a1300050000cc041e000100010200461900010f003f8e06c293835100160202f7c28e000170000f8b8afc34003100000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f300113811000c141500010000090c00000143000100020002060c6400060a10000a061000080413020001021a002d4f++unpackRounds 32 128 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a612020192030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868307002b0f01580100c9048afbc80ff7ffc48404002b060102004f00e801a7fdbf15aaf8cc1eb5abb400ae95b4120206018c04049800310000bc00007101003f15fde1fa1ea2a3be1387c4b000380900390e7e0506025002d50615003e1990b3be1cb7cfba84003e03f8c2b64000460900487e0623045800009508004a000056e5cf862fe2b3f201fae6ed01cfde9900f100420ad5d9824007004a0f009c0000ef2c86deff48001400004c2bcdfec2058db8b105d7a8da09a1ede10eea8eb205f00050521c00517808040204046300520e001409fa84b6219ac28805a6848804dc93df01f0004a07c6aee2400d00520e0704064f00a536ba9bb94a00140000521eb3e1ac0191ced8029f82ac01d592830aad8fbe07a3dfd009f01200520f01620400540ce0e5921b8fdab6850054018584c9400054aab3f13100580d00591068093800b406005a079dd1ac20d2ee9c8e005a06c89830004603b0d1840197f18f81005a000e010d081f005a39dea2af4c001400005a2299d4d004b5d5ce088efee301cef4f201f0005a05f2898a14fba380800e0059041f02060c005905d6eaf81eceb2de8400590bdaa0d54000450292c2e17d9fdd700f005a0602020600016f01a900005c01e1b7e022c3e5f68e005b0fcfd3ed40004803d9a99504bef9ee1beacbe8c0005f541e0060680a1009040c0001020304b501523da9c4a14900132fecba23f5b19c0880f7c011819f93059a96e404f0006309e5f8ac1abfa5c801aba6a0c00067381c2e0068600b0402041000090a050204c6006c040627006f0100132fecba1fd5a4de0ca183fe15a1abd100f00068cedcad3100701e8ac7ba02b4c5ca8004007c011f007f08124e0c1009041002020b020408e6011704040241c9d0df7d001400008614f0dfb44000ad04001400000c0000101af4debe400086aaa28701fac9fc7101030396ed944003008d0f008f0a064e0f4a00910600930402043d00950b94b1e412a1c9868800adfc04f4d8ef1f94eafc0395e8fcdb006d55d5d630009e07d685cb0a8690808402009e011f00a00602083a00a21106200096020202080250000100140001024498e78d5e00140683ffe817b1fb828000180fb5cdf540001801e49dd601cda4b21a84b9800c89b9d00aa59bf901a4f4a60395e8fe0481e9fa05caaec509baa3a20ce6b7c70f96c1fc61cee2cc0009b0948d09b094e2002ff000053800000001000000001e1202060ce000060a0202040206020202044e13c0++unpackRounds 4 4 0x20406b1c78e61cee3f201a6010400040204f386b606f0001c01a61401920264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020192030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q8:List Round:=FullCountInput.inputs.zip (unpackRounds 32 314 0x1602021702500f00f910072f04c00e0b009d0e13a4ab4f03dc0ecdb53818f60de48538002a27a39832e5cf0000003b98a413a4b000f802f60ecdc2380f00e531e5dc0a025f170a6605dc2d3f1b03c857582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380e00e327cef43f1804ba05c82f1a0c3e0f1500f20f17930de4953008830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f081100e3219eae16025f1605ab05b42f1c02d60f05aa070b00980c0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080f00e301001bdbba5f1800f2058c2f1b0b430f05ab55180a00980c0a96e34f1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470e00e316cb803f0001001505aaf21f1604ba0f00f20e0a00980e06b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d40000001297ac0a8f13002d0e1f00f2da104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2c61f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290e00e30ad2ec3f180fa204ac2f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb91102d60eb1dc04b3d4600deb048992380d00e3010898d24f1800f204882f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380d00e30106aafc4f180f8003ee2f1b06800f067f55180a00980a03bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380800e30f02a504e7f432180f6b03d42f160b000f00f20e0a00981002ba974f0ccaedcd2900e3f51a057d018de538095df8c202ba4002cd01edd8390800e20f02a003d9d832140f460c1f00f0c0104700f0edd32f00f0c2ff2900f0018e8900480f0d7ee900000005bdc801edd6b7000fc38a290900e0a21f008fdab6201900eeae1f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380c00de01f5c03f1800ec03942f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280c00dc01b0943f1900e9fa1f4605747f9f2f057464eb280574451805820009ed3ca100020002e5c67fa2a503bf64f6280a00db010073be4f1803a302e02f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280a00db01004bfc4f18057202b82f1a00e90f048d0411057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280700db0f028f33c42118057002a02f1608160f00e90e0a008f123cd33f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f13002d0a1f07878c104600e827bf2f00e818af2801e0000010fd025601180ddb0000005eca27c297000e18ba280c00da14a02f1900e8f81f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370c00da0aee2f1900e8de1f15055d0c1f00e80001d503039b0e008e18118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370c00da069e143f1400e80f01cfc4101500e80e020502065f03960700e80a008e0a0e8f3e000e09a72800dabd1900010000e4038f0201001f880e929401eb0009b4370900d90f05abda1a2016038f02019c3f1501cb0a1f00e70e0a008d0c09ad3f01cb04c52800d9b3000239002e7d00000212a609b286000e04d2280b00d90101a8084f13002d1002040201842c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370b00d5521f1800e2721f1500e210050202045f00eb00002b55150a00891403c13f01d3a91900d4411802c20401b805ae03c64402aa0001b4370800d301001e104f1300e008020402582c147f000d0d00d30600c5060236051000dc57580055470a00870a01af3f00f1491800d2231801a90100202413000efc01b23000c556180900d0010c183f13000102040212345f00dd0b0600d0081f00434f502700244d100a0084024f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd120204021a2c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 463 0x160202170250000d052008510c002f0b46018701884001d285182501420803d5d29d026f009f851a0b3c05009fb102220284ded1d53803aa01100dfa2890d23f01f4049a859c430e01c5fa8ee65396f26f1f62c6f9976f88b102d688ee03d5d2a0e00010038b8b90483001b501179a84965f0dad0a23080106020be6475f2e00010f0c9383018430083881182201320a038b8b8b5f01b9f7c2b93901b9ee81c93901b9019694c301c5b0c988110d7a08f28ef04f0501b89b1f01b89f5396f206e7e1e26f88b37bb1a0038b8b8e03fa0010f7c2c6392c01a2d21f3301ad10020bd2445f25016810000d3f00167f01803300d37d172001171802f7c2c15f01a6ee81d13901a6dbc5b3024900ad5afca33701a6000f0bc2cd000997c1c46f01a607049a02c9a74096d9600301a005e3fa9202f7c2c48f0010ee81de39290190159f89c41a5f2c0001020bca424f21015b120f2f019a0805020202797a7100cb77171e011a1202ee81d95f0196dbc5bb3908e2020088931501780035c9cf47150196099ec48202ec82c78f0192b79aac02fa9a9974016febd6a602c8ce9b70018904e0afe202ee81dc830010dbc5c8391d01790f016b13ab91361b03010f14a40bb0403e00010a1c1a1277782f00bb75171b01071002dbc5c35f05e406007b9b11008c060171bf1101812ec79138040740b01f0181c08dde27e1fb029fc9f001c2ffeded017c03d8d9f602dbc5c689041aa0ada8391d016c0f015011c4e5c04322017b0f1b040b963d3321046a121f167b02062100b677780075461a01001002a0ada35f09a0070076c71005b9030076810024177320faed3703090809017306d3b6c027e1fb5cca80af017602d097c002a0ada68910bd01fafad44823016c0ff1e2b01a5f2102f10f00780afc3c32210446160b2f0bce75762809af021a01020e01fafacd5f00a8f3f88939016add002b17050181ecdf47044c0c06016a078eb3906f88b37f017676b88201fafad27d0010f3f8963921016601000ea4f3ee067f2202cf0f0174e23c222105350600033f0a5503016d6b161900fc0e01f3f88f5f0a4c030074e714001900016cd382f9350337000284c2f257016c070a069404d9cac223888a01ea81a15396f201ae82d627e1fb36d5bc01f3f8940dff0ef10001e6abf25720014e01000ce9dbe26f21015a04042f02aad03b2102aa0a1416300f08e36d6e211c01550a021401e6abeb7f016c0000668517032bcceead0149052e029699a8470102bc0f01014a03a392905396f273d5a801e6abf0ef0eba01d38390481c0144a8000bbf84ba0e7f2001540a020abc375f02a30a150fa50f0001006b281600e41801d3838b5f0064b91b0142971a064f000d551ba7a1350c320908014601d0bf5396f228cef001d3838edf0239082201410aa3df824f0188001f05030aa8373f1c03c7100d2f03c605014965151300d3140601cceebf6f02990600638111028d02006395150c07030063a4ff230303c9b302a9a2c603fc9bc19f013e03dbf1b62ce0d801cceec4b50e5401bb988e481c0133861f013e00200001021609fe365f16099c0f013b010abf06013865151200d21a01bb98875f0010aad79d39012ca31b113458cba03803b9fb1e086504b3fca401bb988c8d063101aad7aa480d012d0f012e099fe037110e021b013809fa343f1408601c1f013c676829003565161200d21a01aad7a300007f005cad19012cf31b10f901e2d4e8480504e2fa1f0131789daa01aad7a8780622019ba5b8480c012d0f011f08a08ce6105718027c0f03a4e01415013c1a0202154f0001010ba76768653b1200d21a019ba5b35f0fce0183fdfb48005f04012c8512070073a7d5380283080132b11e038904929f8e019ba5b6840ebb0183fe884816012b07ace4da4f0837001c013709c6343f1604c4021302144f04c0081201390a1200d0180183fe815f0f937fd48d38108473a7f93810846bcbf33805f101f9faae6f88b37b012903e2c6800183fe868d000f7fd49a380b01210f010406c198b004571a00350f006509ac343153012e7fd4933f012e73a88138012e6bcc9738003d00011f358b24025ccd1c012ee9f0c67fd4986e000f73a88e380b011f0f012105d9a6f4461f012e09922f012e03220f2565662f0129001100c61873a8874f012e6bcc9f380f1f67f1a9380f1f2dfad338012efc13012e050372cafd8673a88c6d000f6bccac3815011f04f8c69c4f20012ef8332f16046c120f2f0df707012a61161100c6166bcca54f0df167f1b1380eea60e0c53808e9001ae0b747012c018af1fa01d2f8fb8005b30d0244a59bb66bccaa610af567f1be38130117010004aaffe06f160125041f0caa08de3334140371181f012406024e030124031000be1667f1b74f025a02004fcd010234004fa91808c4000ac7dd4703790c011d76fcee67f1bc6806c260e0da380b01160f011903edd1fe0a551602530f0125c4141501251a1f012700024d636423003261161000bf1860e03f0ab0000050b3170116cf1a08a10054b9a247014002100501204f94b460e0d86f06a7004dc6be470b01190f011b03b2db9c451408880f022708ac2615024e0f092d1110024402003563640061461000c2164dc6b94f01973dadd7380119cf1a0566011400538f11024ff817011ccf01fc8ef64dc6bc8e0682003dade44714011702fcb6d4185f0001001901220890323f140345140401020f5f0014061100485f60230237011000c0123daddd4f0246040051d712023b000051b3160383001d8db2018bb2f801a9e3a101a4d18248878104f70113ce14011301e2d1b43dade271065d003af6e4470c010a0f07f3c8add806450e00010f056507f6323b0c01150f00300a0727032a5d5e230326050e00b3103af6dd4f000f36a4bd380048e9002a082265b182370227c5b0cc01c5b0cb72010c9cbd863af6e26404060036a4c8471000fd0100029eaed60c7f13010b0f07f80407dc304314031f121f010a060107060e00aa1836a4c34f0041f31a00fbef002a051e679ad83702191eb0a90189dbd236a4c6a602dc081200fd010001f699a814028f19051707ca2f3f160517020b023f04165d5e00005b580d00ac123488f9005f042329fef73700390200fd9b140418030043bd13031603010501a9a2ce3488fe74000f29ff84381100fa01d393b44f00010017010607aa2f3f1503dc0c092f050b05010459150d00a90e29fefd005f05082895a33704fd020040e114030f00003f14aeea5cca80018fafcfa40201fa42baf229ff82008102212895b0371000f40101b4dc9a5f1501020a1f025f078e2f311402021409023f03020300fe59160c00a30e2895a94f02022385e93800f2871a002000021796e85604fb021000fe348b8c2895ae60041d2385f6380b00f20f00d401998cfe0851170305020206f44f150201081f03025b5c24003059150c00a3122385ef4f011600003c9116003d021bcf894700210400f2a9120101a74288e62385f47404151eb79c380f00f2010181aaa0106f130100081f0100de2e1432000d0d00f30600e510022700ff081000315b5c59370c00a2181eb7974f03171bcf913800f1cb1a001e020124003c950000004000fd33aec01eb79a6202db011bcf9e471000f36cfed2164f16010202020406ca2e167f06000d1c0202174f001e10020935002a0001010a0c00a40c1bcf974f003f0214003ed31100110100f1b91500230200f1a3f95195f81eb0a98300fa5b81a21bcf9c61000f17e2e0380b00ec0f009759daa4044115002f040c020406a62e7f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea2498c432e5cd0000004dffc617e2de00f4000f14abce380b00ea0f00974b8ce4301900f906902d3f190001021f004e595a00000057640b009d1014abc74f003d02140039a511003e02110039ad140001002581ec32e5cf00000044818214abcc01f7000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac4130001020c02040205f62d8f++unpackRounds 32 425 0x60000000202020266eeaa01a4f4a600f0050028021f002804c3aac308e98f828b00280c008405dfeb8907ebcdda8407002800002f005f0a98d78e089890a50cbdf4e4c4002c44ffd632006d0ea60404025001bb0613003502fa9ae40c829af23bd9f2b3003b3fb9f3de46003d0e9a050c050260043704088cf4bd79d3fb4edcb10fcb92884edcb179d3fb02848a09f603cd011700470e9207370aac0000490414004a03000e4edcb10ceaf3ac4edcb1a000471e9ab130004e0a004f06170050080e070440030a0aed93994999c77b00510abb8f8401e6cae005c2e94999c70291c9f602a2a4d207f00d0053041f01170402280055000069f608e4eae253005501dbe78b400041a4f9873100580c0059100e8209065904b00004b40a005c010070990d99dff253005c90dc9b31004801e187f42ef49406d8e7d0b000603fb9f3e04b00640e820a0402040e0007020402c50068060427006b0000140392e5e70dd8d8c003bcef8206cfd4e901f0006202d3ed9b400068df839279e4be610074d41e0077080dfa0b1009041002020b040ad9007d080cc3b7bb5e00121eeee60aa783f27000a2f31200165de7b205a2e1f205819bdeb0008c2fa3a53001159eaeb2310200880f008b0df80e04020410020b9e100600030291041f00903cc4e01eeee607c5f59ea10015cfaac73cc4e05de7b26baefc06d7c08001f100a20390b1f93cc4e06baefc018d8ada6e9bf502f00600940f040095040de8114f02d9081416220514060e00980000a98c0694fdf85200ad6baefc05a6c8da7a0082d299fa74b2c56baefc90009d0696d0029490d27406009e0f009f0a1e00a0121101630c02020545046902136e080fa4c68f74b2c553a7c108b88bc600fe01b6a174b2c54200ab03cdb5980383bb8c8000d393a1ac3001838eded801bed6c002a4c9f303ee99ae029cf6fd04b79ea008f00800b83ab0838c4f00bf0a01ad0de8133003b712020b020c550bcd0506200400c7081f00cb02001353a7c106bad986700018038d9ee14000fdcfe68a3100c905e4c9e04000e26a91933000c28eded835d6c603d5c1993cc4e005ebcbee06fbb89108b286cc5bb3c50df100cd82c7ce300e00d80f01d4d4100100dc12020dd2175f01db160204111400650f6c0a10090300041f030c11a1f8cf41034483c2d604e3eeee7003800600e6000030048ddfc84004b29dd021064b0000e635d6c605acabb17000ff06db9cb44600d901918bfb3cc4e0018feca3b000e2a201d0b1ea521200f5011f0600f80a1f0358d01b0631065d09022003042415e601021d0e06370618010300090c03fce6ca43011903f5c6df068b92888a01280308e303e5c8f0058ff2f180010108012e08d8cef44000c68194993101074282853301080183af9b02d3e1868814010e010035d0c1d66f0101150f094b0dce1e35025d0a16a300000d0e44026706110e011e080404128980f37f0e98d90692c7fa5200160382a6f74007f6d443a89e03f5b0d882046d0601280001469906b5c1a65e011801b6c884199e86188ba574b2c502b9f7a002d7e3b506f00119c603a6bce906ee99c253a7c171dee71d013a011f10013f0e060dba225f0c02ab06002f0906110f00f4041c014e000014929ed90582af807100180492bff140015b83c2d431014b04dcb8fc4001c1fcdec131012d03a6d0a240014a00002dbe07b3bfb7079cc9ca96013e26af8a30016e03a0ffc405bc9e9987002104b198c0059dde8708cea2bc1dec9500f3014805bda334011e78f784331f015d011f120162061f01cf020db82710510b069d161f1286000d7704121904c810139999ed5f09ce86a0da02e9efcc7010b0a56f88b342017601b3f8ff02c3f9c88000260009a5030175000195c505848a965e016695d8d66f88b36109019a07c2a0f4188ba502cb9cdd0188fffa02c8bdbc04e3dc9108ff016ba001f9e48852013901e7ffb84727018e318c89b04f1801980db62c044f0c034d0302113f039b0401176b141b0c2e0402040416a9ed8b8f01a886a0da01a7d0a6701585e5b5cb3101ab9c828830019c03d492c2400ce402034b05bf8fd640019c00005f04e5d6e50694a390880344d3b9b03101c00b03a2c01b01c008d2b9ee40017200002a0301bf0d03722ce7e71a84aa68038cf0889e6cc5c7199e8643a89e68c49a1ccf8d9404f02a01a8011f01ac12121801ab041f00080a0d9c334000120a13100a400e002f0f0307102401bc08020e0032e5d02cd7b8af01cc0486b19f02d999d48a01da8627e1fb06ba88c407c69fc7c20b030599aaa25396f205e6f1d2ba00270008ad09062c07d7c180048cdf838e0030030c03f804bdbad244f79b1bfda7af01b2c2ea2801530001d404c9e6da463101d42cd4e9c84f1f01e00f01e99a3620250404081f012c021900010f016902000205c5e26e067232e5ce5cca800bffe45396f201ae82d627e1fb0496faf608f002120383c8f24e020fea0f044b05b4b3b24d047a0510021706c191d24f024700046a0380a19a4302168017021601f582864e068f83c2d6300195668ee14dea9d01c2c5f8a039020d011f2c02140602060208020d803f090414cf220458140603020d100d020c0000090208ef320471121f022ced1104900000ec9d0001dcc8f26000230598fc9c4002340281c7cc27e1fb05c0de98bc070d0b023504b2b28c4e0204b30f0daa06afe6cc54edf27d04b4821b07090b023303a0bee80380a19802939ec5ca04538204c2c0be02cff5b59301a50301e8f0889e02e9979770022305d7ffc04044022d28dc98d04f3202380d8046020414020f029f023d130220023d15141d0b4e0e1f005f02040102402804a70f01a10e01f305c5e2f501026000edc11206f4acdbb13604cff4ab9a31024d0804a705f4d1b24c04d8060f024f54edf23f04d8a819096006025104b0d7e24d04d6070e025107a0f0aa01f2cb8a8f0929b2b0d202e6a9d1199e866d82d2d0020403ffb1b4000105c5e3904a02452586c6b002060c7f30024d0402083f020c0ce64e02041104061a02041504d0000c04131f06f00401130202120f02029f091dab01ac33005fa910380643060600004f00eccb120256a31805c6000187a9fa560285000712021c092705f2d3da049590f38b0710f41a09260b0259029898ae4b070ff419070f06025a0588b0f602ebd6a8029aad84ce06b14096d9199e8602818ba203e1a2bfe3025506b4e0ba4c023a929edb019591827000090589f0d64148024f8e1f02570200060a02203602520c02060cd2536f0005003102020f06c7050225025801a701a840014ca51435082502040e0589f0d17f06cc011300e5ab1000f5021500e59310036400012300e5b112050259038187f273a3a84096d9af025a02ffe6824406cdf203a194a85a02280003025906cad09c4f17025909aaf8de4096d7199e8601e0979def022e02d783f44401fe30abe201e99fa00589f0d4b7002e04dfc1b84546023921fbbba24f0244000470041433067c02040ccc561402048f000d062d02361005063f0671000130a301a40001a16634019504dfc1b34f0010c4b89b38022fd51b0455011400d5c1120474fa17066e09023303a2e4da049a859e8e04730b06022e079597ae04b889a68f025c00046e0c022f07b7b1b84e044d2396a73401e2079cf204dfc1b67305b404c4b8a8473c0223c41f00ae1f83f8de1802047137022e0a1f02cc0cb654144120000d1c022f01f91a0202021557001d0e0b020a4104a79b019c36011999123001850e04c4b8a15f00010300c9dd140216e51b00f20000b80384bbf1018bb2fa84043b0b030215079396b401f9fab08f043e0907021608ab93dc01ffa1ab8f042e0a021504b889a474a59f27e1fb01d2b7f80186a0d86f88b30181b3bc04c4b8a60efa0373000004b79fea663c0205dc1f020e0612390001020406020ca652168f20000d1c0202174f00271402020f02020e00000b020208d5000c95019630020793152c01691404b79fe3000001029f00b8ef1701f40103d5d28b5700010046a6a647002ca9a2c603fc9bc1018fafcfb00601fa048ca8be4f002f02c8ce9b43002e000901f90197d5e26f88b17f01f9cbd401ea81a15396f203c3e48427e1fb4096d901ffa1ad08f101efa0e49204b79fe8740010f8d0fa393801ea1c95f7820e5f32000102042f0044984e222e01a80c090202060003028f0057018d018e41006d8b152901590c03f8d0f55f00d70000ae97170010011400ae8afb0231009e010001e892bd018fafcd0001c5b0cc01c5b0cb005195f8018bb2f801a9e3a101a4d18214f5002400002ea9a2c615d4bc60002f049a859c02ec82c727e1fb029fc9f001f9faae02c9a74096d90af3002004a8f7e801ea819f5396f25cca8001a9b78009ea8402fa9a9b6f88b302ebd6a601c2d69a03f8d0f80000001cf7000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc14622f0001020a2f0001020bfe4b40++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ec0010200020205a1cbce018ffbc009f80018040203f080a86a001d9213001e1a0ea602040000020490002139fbd0310026040027080ea6030652002803b684d801aaa2878314002701e49dd802c1c6e68f0027020000000202020266eeaa01a4f4a603ac94a307d1f8e21ccf8d94000144ffd6e01202060ea60418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ec001df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q8 : Segment.Describes 6 13 1330644130 1417710524 5 (result 6 13 plan6q8).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q8 : Segment.Describes 71 13 1330644130 1417710524 5 (result 71 13 plan71q8).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value8 : ones 6697415 (unionWord (result 6 13 plan6q8).2 (result 71 13 plan71q8).2)=6613487 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual8 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+8))+87))).card=6613487 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=8) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q8 good71q8 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value8
end PrimeFourthUniversal.Cross.Split87
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card=6597485

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card=6629343

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card=6665725

def H4 : Prop := ((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card=6663529

private theorem add_counts {v9 v10 v11 v12 : ℕ} (p9 : v9=6597485) (p10 : v10=6629343) (p11 : v11=6665725) (p12 : v12=6663529) : v9+v10+v11+v12=26556082 := by omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  exact add_counts (v9:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+9))+87))).card) (v10:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+10))+87))).card) (v11:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+11))+87))).card) (v12:=((range 6697414).filter (fun j=>Rep (240*(1330644130+(13*j+12))+87))).card) h1 h2 h3 h4
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q9:List Round:=FullCountInput.inputs.zip (unpackRounds 32 194 0x91a041104504100e70a96943f00f3b81316450100f5881200e70ecdb637008713a4ac38a000e706aff23f00f3b213001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f00f3901301ebd61702b50bc2e437016f0de49638a002b5058fe63f00a905c2c03101eb0711d40a96dc3802b50bc2ec38a002b504b3803f00f3841300e7c2e426048306b0bc3702b50a96e438a004830488be3f00b204b39e3101eba817081605c22708f806b0c239a10c7fbada2f000c88dc2200a204b3c23500e70590270b9905c2f439a001ce02b9c83f0f32f8130d5989802600e7b3ca2801ce0590b638a0039b01ed2f081102b9e63201eb9c170d518986280e30b3d229a001ce01c2b43f00f3a0130aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f001601c2d2310189edc426047602ba9237008803bbaa38a004747ece2f056a018de631034d01c2f6350a9d01edcc37047102ba9838a000e564a22f0b7f7eea210e95018e8a3500e4c2fe2800e4ed19a1054f44d82f00b064c021046d7f8e25054f018e923700e3c38629a0046b3c842f000744f62101e0e41603897f9627046b018e9a38a001c426ee2f0055013ca23000e2459a2500e264ec2700877f9e28a0054c17e42f00ed8c1208ca3cc625046a45a227054b64f228a000e210bc2f00e2188221001b27b02508bf3cce27008645a828a002a60dc02f00ae10da2100e218a62501c427b827024a3cd428a000e208de2f00ae0dde2107090010fc3407bc0118ae3600e227c028a00385031f000708fc2201de82160771118427038318b6284700e2091a2f0d053e0f2400e202f22f00ec9a12038109a025045f0e8a270087118c28a000e1601f00eb901200e004be2500eea81800e00e90289401c00f04407e1e00e003b42500e004c62701bf09ae284800e0081f02b30000050000b302042e012c02181b00e01d1f000a1e00003103f60001a2000152035703ba2500370000d204ce247300df0f1800010200413f0053000325010037421200ecaa180356c2194700de020e04020f5f00dc02132000dc021400db0c1502cc531b1600010200493f00162300003101ba2413020d4a17008701b0020054581700d502142f1700d32c04110406021a7f1600cd471f0001060c00c72b1f008f011900c12c130079500228001238111400bb0a02023f1100b52a04153f00981c04173300220a15004807011c33180600010f00190900260097081600dc3202280016141509008d061f000803070083241f006817021a3500010300711d1e27001a1b1100430a001f010014020025000a1014003a0000090c140057041a000107004c1a042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 215 0x904160411503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48af02ee8fe7b93f001800010700119f000213ca1500faf7c2ba3800fa038b8b8c48af00fab59a8d3f06a602a0ac3106a6000213b41500faee81d23800faf7c2c239ad00fa8c07bc9ccb5f00fafafa9c3209660002139414004c02010abc1400faee81da395001f402062f3802df0f00fac9e8f13e011201f3f7de41020dc01802da02010a9c1402da02dbc5c4484f00fa0904163f1802d156532f1600010f003f8e07dd91d15101010403d4010103821402ccfafac838009102a0ada4020009b0948d09b094e2e81800ed060e2f1700ec2d1f4702c4ccedf03f00f9da1401f7de18114501f3f88a4702c4faface399e07560f00f5b81101f48e1401f782fe27066b0200fce414075201f3f892489e01d80f00f5d21101d8bb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e44f049501aad6f04100ecbb97fa3600eccceeba3801d7d3838c399f02c1010183fdb25f00eb9ba5803200ebaad7963601d5bb98823802becceec039a000eb7fd3c43f005d0000f7ce10065a0300f9a61100fa9e1a00eabb988839a0065773a7b83f00f6d3e2220d8f0200f8f412026f0200f9ae14065501aad7a448a000e96bcbd63f019c73a7d631001e7fd4863500080001c283fdfc3400e89ba5b439a0039d67f0e83f00e86bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f039c67f18431000f0001eb981300e773a8823700e77fd49638a000e74dc5ea3f00b260e0a2310bbb67f1a8350ca26bcca03700e773a88a38a007383dad8e3f01e8881301ebc617065167f1b03707386bcca838a002b53af68c3f00593dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f43f00e73af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488aa014f000736a4903000e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00593488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00f3cc13039c3488ec3500f6be1900e73af6de38a002b52385a03f00f3941203940100f5f01302b53488f43702b536a4c438a002b51eb6c83f00f3be1301eb9c17048329fef837016f3488fa38a004831bcec83f01e8b6e62201ebe2170027021100f6a213048329ff8038a001ce17e28a3f00591bcee43102c4011200f50000e72385ea3801ce2895aa38a001ce14aaf83f00f3a81301dd011100f58a1100e71eb7923700882385f0384801ce0e04020f4f00e702132000e7021400e605008e02102400e713a3dc3f001614ab9631001a17e2cc3501830200f692130001001eb7374800e7091a04110406021a0415af00c21c04173300180a15006000181b00e70eccec3f00b213a3fa3100e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00b20ecd8a0141001a13a49c3400430200f6c21300e717e2dc384700e702080202020a6f00050000ba02042e0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002800000b13a4a433003800002e0114abca02005473001238110016141500010000090c00000143000100020002140402060a94000a061000080413030001021a002c4f++unpackRounds 32 296 0xe02071602020d060208a00906e24498e78d4f00100000a20400d20400a207f4ecce40002426a0feb80fb5cdf58000960000a20bdafdbc05caaec509baa3a20dfdcde701f0009611d7faa4401d00a20f022e080208054301630102032f081f00a804ece9c824d2caf28400c0a501a183935700242ce7d7ec15fca7a9800080e49dd801dafee37100a810cce495440084189ed3d8400800b41e1f00b74e130e02071602020d0602140302090c090a03fe00ba0201029402024adfc0c16f00100000c00400f00400c003caf8ee4000242992f28a1793bdc98000b40000c008a1af9a01aaa2870c89b9d014a1c9f701f0000c0000c00287a0804001a4dbf4ae310900cc011f0200cf120234160e5f02b81c01110402020c070206a403c40402cc041e00d94d8cc9f5400010019883e628a7b0d41d95acdfc000180000400000da0000242bbffbbe19c0c6fd8002c603ac94a34000fc12d093841ae8a3ab84001816ebb0e606f78d92089890a5c000e004c3aac54001d888fde2310800ec1400013f00f10e00eb04060206023419048103f906032b04053b1800010c01a552c1eeef49033aaaaef012b0c0a0700107c405a8e9f95601179413011707e696e64300230000f019eecfaf48002724b09c9a02b2c0a979d3fb03a1c9fb00f000f0d5a6be3100c5019ccd954400a20f9ba8ec61cee2cc800600f00f00f112160400f0041f00f10201ef0202113500100e12146e0603230c0313081f00f710c492bc0ae7b3c179d3fbb1014e01f4f2fe4000271d92befe4001330300ed00002300002f14fd9cb81db7c6c584002b20dbb6b803c9d6c979d3fb0593a99c01a4f4a601adf9a203a1c9f909edb6e310f000dd04f1b2f74000b216b985e4401000f80c1f0a00fb341e2f04621601020d0e000b020a05ae0344010a022a040402064f01080cc9a4a64101240001051b8c959409fedb87800027cf80c631011c17ddbb9422c4eed579d3fb23bbd59406a9f5a504f802550000dc07ebcdda06bba1b20ef5cbbdc000ed079ebcab79d3fb14eedb9a02fa9ae200f400d604d78bf44010010b0a1f0b011004020a060222217f047a1c0202154e0010081408011a0f00c8041c011ffab2a233011fe78bae000108aaa5b8920136a30012f485906c0163030119000c013515bdb7cc4edcb17f010f08d0dcba40011306cf80c401b1c3d483120126011f11012b04062f0019061a26300b013002002f200251041f0c3085ffdc3400f9000145ce01200147c41002820001479c05c1f5ea06c0d8a79a014ba118014b1382adb603a6ddaf0a98d78e0590f1e705d6c1d779d3fb0cf8f5ea06d5a2e303a9b8a301e6cae007989a8c4999c70387e7f623f715011d0f1e011e04021a2b4f1804290f190121041f090ab2d89832025388140001000136f201003a013bbf15013b10cfbba401d1d2d10793c8bc06c0d8a501e9cd8d000892ada40892ada300000b80bff20b80bff1010e85fac81df71f01140f1901152c1f4d0210fcffe23f0123c41408e30383d1940383d19382011fac10011004d3b79e04d3b79d000daac6fa77ee9477ee950200000685dbc20685dbc1000005ede3b005ede3af000de78be01ef4af04dfaf95c43f01070402f9010109e81401a102010ab41402ec0daac78048ae02ec0195f7be4f0106a9f0230211b21808c70be2ecf047018b0cb694ba48ae03e51cf6e83f020e8bea2302110802ec030109b81403e60be2ecf848af0daadec42f01060410b5011301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f0107f2f023030dcd8bb83601a102010a961400920adfaaa248ae01f401bcc0e14f0107bc1409c4000109040abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f0210ca140213e01808ca02010a9a1404e209cd8bc848ae01f402b0a3874f0064000107cc1005dc0301090105dc03010ae81401f409b5f338ae0abe8e02e6a4835f0107a41403e8020109f21200faf3d32805dc08c6eaee49ae03e80388f3df4f0107a81400fafff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0107cc140213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f02108a140213f01807d002010ad21404e206fff1d848af01f4a6a48d3f0064000107c81000fa01110109ae1200fa02010af814009206c9f0da48af01f4d0d3a93f01079e1403e8030109ee1100faf5abb63801f406a7a0fe48ad04e28e04ebdcbb5f01078214001f89f0c23601a102010af614009205f5abbc48ae01f404f8f4f94f0107b7f02300fadfc1a63600fa0589f0ca4701f405c5e2fc48ae03e805b7c3e94f0210b200000201540109941400300211010aac1403e80589f0d248ae00fa05dac2c14f0107c214020401120109d611010a9c1a00fadfc1b4395001f4071604020f5f00fa02132000fa021400f90c002500f9082101f4a589d33f0107d1ea2300faf8d0e63601a102010ade1400010004c4b8a2574f00fa09041604110406021a0415bf00d41c04173300180a15006900181f00fa8c06b8d29b5f00bf000107d81000010001098e1400faf8d0ee38009b00003604b79fe4444f00fa0f00090a1200050000cc02042e000100010200461900010f003f8e06c2938301610064f7c28e0141001c038b8afc44003100000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f3001238110016141500010000090c00000143000100020002060e0402060aa4000a061000080413030001021a002d4f++unpackRounds 32 131 0x4000002020204bb8a8f09ae90c6e0001e0d001f0410002001bec0d844002401a612020194030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f08002b0f04472a84eebd02898b868407002b0f00c50100ca048afbc80ff7ffc48406002b02002f002da7fdbf15aaf8cc1eb5ab82b5003095b4120206018e04060104b700330412003401fae6ed15fde1fa1ea2a3be1387c400f000395219003a01800504025003300614003e1990b3be1abce8cc01fae6eec500460d00481868060a05040472009507004a01001005e5cf862de7cd8401cfde99058db8b101f0004a01fddbc84007004a0f009c0000ef2c86deff48001000004c05d7a8da44005408d7fdba069290f88000500c00511268080c0704067300520e001009fa84b626c0c69004dc93df0191ced807c6aee209a1ede110c5cdb20df00900520c02053f02db36ba9bb94b0010000052029f82ac44005a0aad8fbe0c88cebd13acae8ec01200520f01630300540ce0e5921fc5b084018584c9c60054aab3f1310200580f0059100268094700b406005a079dd1ac2588c3ea06c898be004a03b0d1840197f18f81005a040e010d0a1f005a39dea2af4c001000005a088efee344006500005a05f2898a01d5928316d0b584c00e0059061f02990c005905d6eaf826cfaa9e0bdaa0d5c400490292c2e17d9fdd7013005a04020208015f01aa01005c01e1b7e02ac4ddb60fcfd3edce004c03d9a99504bef9ee80005b1a9bd6f640005f541e0060680a0e02070e01020304a50062043da9c4a159000f00006311819f9343006f00006309e5f8ac01cef4f280006301aba6a0400067381c2e0068620b0e0904120102070206b6006c060429006f00000f2fecba2bf6a8dc15a1abd1b00115cedcad3100709a96e418f0b0d602b4c5ca0396ed9400f1007c38012e007f12500c0e02071202020b040208d701170404020241c9d0df8c00100000860400ad04008600001000001400008600007e01fac9fc40010300008108e19bda4002008d0f008f0a06024e0f5a00910600930402043c00950b94b1e41eab82d68900adfc04f4d8ef57001b23d4f68040007155d5d630009e07d685cb44007a0bb0b2884001009e011f00a00602083a00a211040231009708020231000100140001024498e78d5e00100683ffe823bbb4d20fb5cdf5c0001801e49dd601cda4b280002427b894d80aa59bf901a4f4a60395e8fe0481e9fa05caaec509baa3a20ce6b7c701aaa28710c0e48461cee2cc0009b0948d09b094e20027f0000538000001400001001e1202060e0402060aa000060602020204024e1380++unpackRounds 4 4 0x20406b1c78e61cee3f201a8010400040204f386b606f0001c01a61401940264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020194030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q9:List Round:=FullCountInput.inputs.zip (unpackRounds 32 310 0x1602021702501504c10f1804c0060a13a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5ce08b2d613a4b08002f60ecdc2380f00e531e5dc3f1804bb0605d82d4f1400f20e1f02d65758221505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380e00e327cef43f1804ba05ca2f1a0c3e0f00f2090b00980a0de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f081000e301219eb0165f1609731205a43f1c02d60f05aa070b00980a0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080e00e30100001bdbba6f1800f2058a2f1502d610050202045f04bc0600f20b00980a0a96e34e1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470b00e301000016cb806f170b3b0404f03f1604ba0f00f20e0a00981006b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d41f107197ac0a3013002d0c1f00f2dc104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2c81f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290e00e30ad2ec3f180fa204ae2f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb91102d60eb1dc04b3d4600deb048992380c00e301000898d25f1800f204882f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380c00e3010006aafc5f180f8003ee2f1b06800f067f55180a00980c03bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380800e30f02a504e7f432180f6b03d62f160b000f1800f20a1f0dabba97210ccaedcd2900e3f51a057d018de538095df8c202ba4002cd01edd8390800e20f02a003d9d832140f460a1f00f0c2104700f0edd32f00f0c2ff2900f0018e8900480f0d7eeb02000005bdc801edd6b7000fc38a290d00e002dab63f1900eeb01f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380c00de01f5c03f1800ec03962f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280c00dc01b0943f1900e9fc1f4605747f9f2f057464eb280574451805820009ed3ca100000202e5c67fa2a503bf64f6280b00db0173be3f1803a302e22f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280a00db01004bfc4f18057202ba2f1a00e90f048d0411057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280700db0f028f33c42118057002a22f1608160f00e90e0a008f143cd33f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f13002d08020402028e6f4600e827bf2f00e818af2801e0000010fd025601180ddb0000005eca27c297000e18ba280c00da14a02f1900e8fa1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370c00da0aee2f1900e8e01f15055d0c1f00e80001d503039b0e008e1a118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370c00da069e2f002e0014047401c62f1e03950f00e455150a008e0c0e8f3f000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370c00d902da1a3f1501141202019e4f1501cb0a1f00e70e0a008d0e09ad3f01cb04c52800d9b3000239002e7d00000012a809b286000e04d2280c00d901a6083f13002d0e02040201862c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370b00d5521f1800e2741f1b00e257582f002b55160a00891603c13f01d3a91900d4411802c20401b805ae03c64402aa0001b4370800d301001e104f1300e0060204025a2c147f000d0d00d30600c50e0205020657002e57580055460a00870a01af3f00f1491800d2231801a90100202413000efc01b23000c556180800d001000c184f1300dd04021202345f00dd0b0600d0081f00434f502700244d100a0084044f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd100204021c2c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 475 0x160202170250000d052008540c002f0b48018701884001d385182501430a03d5d29d026f00a0851a0b3e0500a0b1120da2011600a0a51003ac01100dff02baaaf24f01f4ec82c7340d01c505c2dd3f0dd0001f62c6f99730017fd688f003d5d2a0700010038b8b90483101b5179a8494145f2f00480a06020be8476f2e00010f0b4f83018430083b81182201320c038b8b8b5f01b9f7c2b93901b9ee81c93901b9dbc58f0249140d8204c0dbdc4f0401b9b31f01b9f41a01b902cddcc46f88b17bb1a0038b8b8ee00010f7c2c6392d01a3011f3201ae0e020bd4445f24016912000f3f00177f01803400d47d172001181802f7c2c15f01a7ee81d13901a7dbc5b3390bbf04008facef220c0a7f0f10bd04e68eb04501a70307a4c9a74096d9510701a101c9f4f602f7c2c48f0010ee81de39290190159f89c41a5f2c0001020bca42025f26019b08052f0498797a2000cb77171e011a1202ee81d95f0196dbc5bb3908e40200889315008b0401869b13160196ed90ee3f0196b79aac02fa9a9b74016febd6a602c8ce9b70018d049a859c46aac602ee81dcb30010dbc5c8391d017a0f016c13ab9136240303021f04460bb0403400010a1c1a1277782f00bc75171b01081202dbc5c35f05e506007c9b11008d060172bf110182f3f7dd39030742b11f018204fadd9227e1fb029fc9f001c2ffed00fd017d03d8d9f602dbc5c689041902a0ada8481d016d0f015111c4e5c043017c002502f30b983d3f046a0a24178300777800755f1a01011202a0ada35f09a6070077c71005ba0300778114166e040077b913030808090172058e85f427e1fb5cca80af017402d097c002a0ada68910bf01fafad44823016a0ff1e2b01a5f2305a10f00780afe3c30210446160b2f0bcd757628003873111a01001001fafacd5f00a6f3f889390168dd002b170309c69837044e0b06016a06bd9d986f88b37f017776b88201fafad27d0010f3f8963921016701000ea4f3ee067f2102d10f0175e43c232101390600033f0a5603016e6b161900fd1001f3f88f5f0a4d030075e714018300016dd382f90145007595babe38016d040e069902dfd09423888a01ea81a15396f201ae82d627e1fb36d5bc01f3f8940dff0ef40001e6abf25720014f01000ce9dbe26f015b09191326020ad23b4f02ad0a1302a0081f08e36d6e211c015608021601e6abeb7f016d00006785170331cceead0149053401a790f4470202c10f01014b01a997e25396f273d5a801e6abf0ef0eba01d38390481c0146a8000bbf84ba0e7f20015608020abe375f02a80a13029b0a1f0b5d070705001600da1a01d3838b5f0066b91b0144971a0650000d5701aad6f1450c37060b014a03facb825396f228cef001d3838eef023c082201440aa3df824f10810b151288aa372f1b03c9120f2f03c806014c65151300d6120801cceebf6f029c0600668111029002006695150c07030066a4ff230303c802a9a2c603fc9bc18f013e05a1a2822ce0d801cceec4b90e4f01bb988e481c0133861f013e0020000102140a80365f14013c1a022f013b010abc06013865151200d21a01bb98875f0010aad79d39012ca31b112d5198813803b60e086103a8c9ac01bb988c8e062b01aad7aa480d012c0f012d099fe0371107021b013709fa343f14085d1c1f013b676829003565161200d11a01aad7a300007f005bad19012bf31b10f20fdbec380504dd9f1f0131e7a5de01aad7a878061e019ba5b8480c012a0f011c08a08ce6471808490f039fe0151501391a0202154f0001010ba36768653b1200cf1a019ba5b35f0fc80183fdfb48005c040129851206fe5288f638027e080130f91e038404929f8e019ba5b6810eb80183fe884816012907ace4da4f0836001c013509c6343f15083402021316135f035e0301370a1200ce180183fe815f0f907fd48d38108373a7f93810831ab5fb3805f501f9faae6f88b378012603e2c6800183fe868e000f7fd49a380b01210f010406c198b0470092031905d209ac343f53012e7fd4933f012e73a88138012e6bcc9738003d00011f6fc524025d021901012e0393d3e87fd4987f000f73a88e380b011f0f012105d9a6f4461f012e09922f012e03220f2465662f0129001100c61873a8874f012e6bcc9f380f1e67f1a9380f1e76d6ae018af1fc78012f0d0257f4e0a873a88c69000f6bccac380b01200f00cc04f8c69c4620012ff8332f15046d14112f0df608012b61161100c7166bcca54f0df067f1b1380ee960e0c53808e8000189f0ca018af1fa01d2f8fbd7012805024afa170128cefed86bccaa610af367f1be38130119010004aaffe06f150127041f018b08de33351403711a1f012800037106012261151000c01667f1b74f025c020051cd0102340051a91808c200019a89a45703790c012202a0e09067f1bc7806be60e0da380b01160f011903edd1fe0a551502510f0125c415150125181f0126020483636421003261161000bf1a60e03f0aae000050b3170116cf1a089d0054b9a2470257ce1401011d4f94b460e0d86f06a3004dc6be470b01170f011803b2db9c451408840f0a5f08ae2615024c0f092b1110059b02003563640061461000c0164dc6b94f01953dadd73801170a058502100041018f8cbc440250018bb2f844011afc8ef64dc6bc6d0680003dade44714011702fcb6d4185f0001001901220890323f1403431801020f4f00010008585f60260237011000c0123daddd4f0197040051d712018c000051b316000801002ea8c0aa01a9e3a101a4d182488781e40116c91801160191bbbc3dade270065b003af6e4470c010a0f07f3c8add8064500010019011407f6323f140115160b2f032704120222010324050e00b3123af6dd4f000f36a4bd380048e9002a082065b18237022401c5b0cc01c5b0cb810108019cbd863af6e27304040036a4c8471100fb01029eaed60c6f1301090f02f70407de304314031d12022f010700051e005d290e00a81036a4c34f003ff31a00f9ef002a051c28942700ea0001052d91d236a4c66502dc081200fd010001f699a814028f1805190a07c22f4f150316020b2f033d0100755d5e00005b550d00ac103488f9005f042329fef73700390200fd9b140418030043bd13031702010601a9a2ce3488fe75000f29ff84380b00fa0f00ef01d393b44216053e041f005e07a82f3015050d0c092f050b05010459150d00a91029fefd005f05082895a33704fd020040e114030f00003f14aeea5cca80018fafcfa4020142baf429ff82007202212895b0371100f401b4dc984f1501020a1f025e07902f31140202141f0101001400fe59160c00a3102895a94f02022385e93800f2871a002000021796e832e5cf0002a600fe348b8c2895ae60041d2385f6380b00f20f00d401998cfe0802611703fc0206f63f160203091f012a01010a00003059150c00a3142385ef4f011600003c9116003d021bcf894700210400f2a900220100a74288e62385f47304151eb79c380f00f4010181aaa0106f130102061f005d06e02e1441000d0d00f50600e7100202090202087700315b5c59370c00a40e1eb7974f03171bcf913800f3cb1a0020020124003e9500005195f86000fd66948e1eb79a6202d9011bcf9e470f00f1016cfed4165f1501000f005b06c02e164006000d1c0202174f001e1201073500290000ff0a0c00a20c1bcf974f003d0214003cd31100110100efb91500010000fb3df1fe1eb0a932e5cd0000005b81a21bcf9c03f4000f17e2e0380b00ec0f009859daa4044114002f041f005ba62e214700f917e2d93f00f914abc138004d0100ea9d1500210000ea891600f91b99f817e2de62000f14abce380a00eac01f00634b8ce4301900f9068c2d3f190001021f004e595a00000057640b009d0c14abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5ce119bb414abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac4120001020c0204020605f22d9f++unpackRounds 32 415 0x60000000202020266eeaa01a4f4a600f0050028021f002804c3aac308e98f828b00280c04bc05dfeb8907ebcdda8405002804022f009c02002a0a98d78e089890a50cbdf4e4c0002c44ffd6320103a8040231070d0613003502fa9ae40c829af284003b09003d260e82050a5300870212638cf4bd79d3fb4edcb10efcb5d679d3fb01c8b0ae3bd907f4021080160047120e82070c0704068700490413004a04000b4edcb10c9c96fa01e6cae01e9ab179d3fb039bf8ce06f0004e8015004f12160050080c0205085101e10aed93994999c77a005105c2e94999c70291c9f603a9b8a305cbdcf603f40b00520f071a040199040119010064f60ca1d9e401dbe78b930044a4f9873100570e005810020e820959013d0004b2041b005b00006b9910d6cef40690dc9b93004b01e187f42ef4944999c707a28198e0005f3fb9f3e04b00630e820a0e09041001050404b50067040628006a0000100392e5e71195c7c206cfd4e9c0010302d3ed9b4000674999c706a89cda79e4bea00074d41e0077060dfc0b0e0207120202090c07d9007a0102520cc3b7bb4a000e00007f6e9bf33300165de7b205a2e1f203faee950a8994ce2fa3a503f0007301c6e2c001d7cbf2800100880f008b120de80e0e090412040d04be083d0602980b009002021a0bb48ecc03cfaac73cc4e05de7b2e200a40ceaa3a20390b1f93cc4e06baefc018d8ada6e9bf506f3008b04b8dac6400600960f009704020de8115e02d9081313c80614020e009a0000a88c06d1c2d85200b06baefc37001d09b8ced401d299fa74b2c56baefce0009f0696d034007d05e9d1ec400500a00f00a10a1e00a2121201620c150e95000506321368080fa4c68f74b2c58e00ab018feca174b2c57300ac03cdb5984000230795c1860193a1ac8001808eded801bed6c002a4c9f303ee99ae029cf6fd04f0009e088cdfba400800b53ab0838c4f00bc0903a50de8133103ad12020b3512820a072003b9010102ae0f00c803000f53a7c108f4d0a6038d9ee1b0001601cfe68a4000c674b2c50992f3c66a9193a005698eded835d6c603d5c1993cc4e005ebcbee06fbb89174b2c508cb85cc3cc4e01eeee663d8e816f10d00d70f0600db1202060dce176f01d716040202005505a900163a050305c80f030311a1f8cf4103380000e503037a0200e500003000002407e1fca0029dd0aa800124e5c8f035d6c605acabb1a000fc0aafb98c01918bfb3cc4e0018feca300fa00df6a919302bac380731200f2011f00f50d10a905025c0dce1b0440065108198a041515c5030215920f01f205010000090b05eceee843011503f5c6df460124c984c401b6c8867000ffe5c8f0058ff2f170012ae94dea9d0b96c1b003819499cb01044282853300d90183af3800d903a1cba44014010b010035d0c1d66f01120e094e0dce1e3702570903ca00000d0e44150261080404128980f37f000f0001210382a6f74307fcd443a832043b06b3a3944004690201250003014208f3b3e201b6c884199e86188ba574b2c502b9f7a002d7e3b50aff011603a6bce74dea9d07bc83e053a7c171de01f81d0137011f10013c0c060dbc225f0102a802152f1770070806100f00f1061d014b000010929ed90882d0980492bff1b100170183c2d4400148199e8607c3bc8e01fcdec1b002cc03a6d0a240014800002c07b3bfb7199e860a83ccdc26af8a188ba502f7002903a0ffc405bc9e9984002404b198be059dde85199e8608b584b61dec9503f3014505bda334011a78f784331f015d011f12016204042f01530dba270e410b06a51601023f0d7f04131904ca040e139999ed6f02100001752396a56f88b363017601b3f8ff40002605ecd1f601f2cb8a8001bdbf8fd63004019308ace2c40495d8d66f88b3bf01710009019709a9b6fc02cb9cdd0188fffa02c8bdbc04e3dc9105ff016701f9e48a43013626af8a01c1d0ae7727018b318c89b04f170195040db42c0e5f0b034f16020211025f09c7006b2a1d0365040616a9ed8b6f0d0686a0da0493a6cc01e5b5cbb013579c828830019a000a9aaef19c30abe45396f205bf8fd6d0019c00002e04e5d6e56f88b309ef81ea02d3b9b000f8019b0001c20b03adb31b09eab4e39e30002e1bfda73301c40a037e2ce7e73807c9898cde3001b96cc5c7199e8643a89e68c49a1ccf8d9401f32a01ad011f01b112121b01b004020a0d9e336f0009001392010f0a4b0e0b020a00076f00050010220cd60e0032e5d07feeaa8f01d50486b19f47005496b1e803c3e48627e1fb06ba88c407c69fc703f10b0107d6c2b605e6f1d2048cdf83ce08b70d063b05b4e39e4e00320708040504bdbad24f015d01898cde4001b9c2ec2801590001de0603e0d9debc313101da2cd4e9c84f1001e60f0b900d9a363e20040e0f0668081900010f016f04000205c5e2cb020032e5cece11f58fafcf01eec6a601ae82d627e1fb0496faf603f003021705c0e1864f020fca0f045207f1cbc64e04800610021c0f01f500024b0380a19802939ec383021abe17021a04f9e83e069083c2d6300196668ee14dea9d01c2c5f8a0390211011f2a02180f01e908020d823f0207168222045f1a1f06c70f1002250006ba00320476121f0230ed0221010c0589f09d01dcc8f28000240598fc9c40010235039f969c05c0de988f04b4030b023606f6d2d84f0204b10f0d8506afe6cc4a020705c1fbdc4004b0f61b0234841a02340687c1fa02939ec589020404c2c0c002cff5b58401a50301eaf0889e02e9979770022505bee1ba4344023028dc98d04f32023b0d80460904160411049f02401504200240041c0b270f073d0502040102512804a00f01a40e01f605c5e2f5410247c114092e03888aaf03f4ab9a8504c700024e08049c06de9dfa4c0031070f024e0288bb984f04c6d619093707024d05dea4d64d046a070e024c07ea84b44f0903b2b0d202e6a9d1199e866d82d2d0022fd5fab4000105c5e38542023fa01f00ab2586c6b002060e732f0247041f06c9e64e04020f06021a040213b4000c031f04871a060302130214118f0054020156a91538061d0608003f00e8cb13024aa31805a1004793a0460106ecfa1f090005f2d3da01fea8bf54edf2b806ea0a024ba81b024b05f2f7884a06eaa61906ea05024c08e38fd0029aad868e021e4096d9199e8602818ba203e1a2bfe30248b307a3e8ee199e8601929edb0195918201fe00090589f0d64148023e8e1f02460a0202353602400a02060cd453027f3501f10e000b02020805028f024700013fa5022636019b0e022f00ebdfc1ab3500ec021500dc9310034b030249f1eee532010249038187f273a3a84096d9af024a99eb9e36049f03a194aa47021b00070249afc2ce3f1602490897cb92199e8801e0979dbf021e02d783f44401ef30abe25396f2019688aea7002f04dfc1b84546022921fbbba204026f045f041434066d04020ccc55046f000d072d022710050603025f06d7a301a40001a1673301870e1f0010c4b89b380225d51b00090000ba02b39ff5440469fa17046906022907bce9f602ec82c58e046c0a0602260afa89e074a59d7f04690a05022806e49ac64f04452396a73401d8079cf23305b404c4b8a8473c0220c41f00ad1f83f8de045138022d081f02c90cb853144120000d1c022f01f71a0202021557001d100d02020a5004a89b019c36007699123001831004c4b8a15f00010300c7dd140214e51b00f00000b601f988f901a9e39f84043c0e021408bbfaea02c9a57e04410a070217048ca8be01a9b7828f04310d01e8b889a474a59f6402140292ced00186a0da6f88b30181b3bc04c4b8a604f20376000004b79fea663e02080f021106113a00010206020ca852167f20000d1c0202174f00271402020f021000000d02020208d5000c95019630020a93152c016c1404b79fe3000001029f00bbef1701f70103d5d28b5700010028e28d02a9a2c8870228018fafcf00500901fc01a3a5dc4f003000022a00002f030a01fb03a2e7ca02ebd6a88f021aea81a15396f203c3e48427e1fb4096d901ffa1ad05f001f0059afeae04b79fe8870010f8d0fa393801ea1c95f7820e5f31000102042f009b984e2330000102060003025f0058018d018e42006d8b152901590c03f8d0f55f00d70000ae97170010011400ae8afb0231009e011500ae8d0201c5b0cc01c5b0cb005195f8018bb2f801a9e3a101a4d1820bf0002500002fa9a2c603fc9bc102a7eedc5396f4049a859c02ec82c727e1fb029fc9f001f9faae02c9a74096d918f0002002c8ce9b0587c4e25396f45cca8001a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401be8ac603f8d0f80000001ff7000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc14622e0001020a2f0001020bfe4b41++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ec2010200020205a1cbce018ffbc009f80018040203f080a86a001d9213001e1a0ea802040000020490002139fbd0310026040027080ea8030652002803b684d801aaa2878314002701e49dd802c1c6e68f0027020000000202020266eeaa01a4f4a603ac94a307d1f8e21ccf8d94000144ffd6e01202060ea80418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ec201df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q9 : Segment.Describes 6 13 1330644130 1417710524 6 (result 6 13 plan6q9).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q9 : Segment.Describes 71 13 1330644130 1417710524 6 (result 71 13 plan71q9).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value9 : ones 6697415 (unionWord (result 6 13 plan6q9).2 (result 71 13 plan71q9).2)=6597485 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual9 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+9))+87))).card=6597485 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=9) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q9 good71q9 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value9
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q10:List Round:=FullCountInput.inputs.zip (unpackRounds 32 195 0x212020f06504100e70a96943f00f3b81316450100f5881200e70ecdb637008713a4ac38a000e706aff23f00f3b213001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f00f3901300e70a96d63502b50bc2e437016f0de49638a002b5058fe63f00f3c01300e706b02511d40a96dc3802b50bc2ec38a002b504b3803f00f3841300e7c2e426048306b0bc3702b50a96e438a004830488be3f00f39e1302b50590a835081605c22708f806b0c239a10c7fbada2f000c88dc2202d2b3c22600e70590270b9905c2f439a001ce02b9c83f0f32f8130d5989802600e7b3ca2801ce0590b638a0039b01ed2f081102b9e63201ce03bb9c350d518986280e30b3d229a001ce01c2b43f00f3a0130aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f00f2d213039401edc435047602ba9237008803bbaa38a004747e1f0575018de63200a3c2f6260a9d01edcc37047102ba9838a000e564a22f04857eea210e9f018e8a3500e4c2fe2800e4ed19a1054f44d82f00efc01201847f8e25054f018e923700e3c38629a0046b3c842f000a44f621054d64e42503897f9627046b018e9a38a001c426ee2f0056013ca23000e2459a2500e264ec2700877f9e28a0062d17e42f00ed8c1208ca3cc625046a45a227054b64f228a000e210bc2f001f188221001b27b02508bf3cce27008645a828a002a60dc02f001f10da21001918a62501c427b827024a3cd428a000e208de2f00090dde21018110fc2507bc0118ae3600e227c028a0038503fc2f06f2fc1201bd0001de82012206da118426038318b6285700e20f053e0e2401c302f22f00ec9a12038109a025045f0e8a270087118c289f00e101602f00e103902100e004be2500eea81800e00e90289f01c00f005501007e3100e003b42500e004c62701bf09ae284700e00f00030a100005000100b3041f012c02181b00e01d1f000a1e0021037a01a2000144035703ba2500370000d204ce247300df0f1800010200413f00540001c5000037421300ecaa180356c2194800de121f00dc0d00db0c1602cc531b1600010200493f00162300023100372413020d4a1700c3b0020054491800d5181f1700d32c020f0602021c7f1600cd471f0001060c00c72b1f0092011900c12c130079500228001338111300bb0a1f000a001000b52a02133f000a1e02173300220a15004807011c33180600010f001909160097081700dc3202280017141508008d061f00080413070083241f002617021a3500010300711d1e2700141b110001090006020014020025000a1014003a0000090c1400570a000108004c1a042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 212 0x2071a020f503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48a900fa011f00fa8fe7b931001900010700119f000213ca1500faf7c2ba3800fa038b8b8c48af00fab59a8f3f0a6902a0ac3106a6000213b41500faee81d23800faf7c2c239af00fabc9ccd3f01079c01023402139416004c02010abc1400faee81da395000fa02082f3802df0f00fac9e8f13e0107f7de2300fafafac03602da02010a9c1402da02dbc5c4485000fa071a2f1802d156532f1600010f003f8e07dd91d1510101ba1400f4f3f8823602ccfafac838009102a0ada4020009b0948d09b094e2e81800ed06122f1700ec2d1f4702c4ccedf03f00f9da1400ece6abde36114501f3f88a4702c4faface399f07560f00f5b81001f48e14092201d382fe45066b0200fce414075201f3f89248a101d8aad6d23f00ecbb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e24f00ecaad6f03200ecbb97fa3600eccceeba3801d7d3838c399f02c10f00f40006810000f8801100ebaad7963601d5bb98823802becceec039a000eb7fd3c43f005e0000f7ce1003b50300f9a61100fa9e1a00eabb988839a0065773a7b83f00f6d3e2220d8f0200f8f412026f0200f9ae14065501aad7a448a000e96bcbd63f002373a7d631001e7fd486350034021100f8fdfc2300e89ba5b439a0039d67f0e83f00e86bcbf431001b73a7fa3502b67fd48e37033d0183fe8248a000e760e084014f000767f18400025001eb981500e773a8823700e77fd49638a000e74dc5ea3f00f3a213018967f1a8350ca26bcca03700e773a88a38a007383dad8e3f01e88813056a60e0c635065167f1b03707386bcca838a002b53af68c3f00e73dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f23f00e73af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488a83f00e736a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f02cc3488c63100e736a4b63501ce3af6d83700883dad28a100e72894da3f00f3cc13039c3488ec3500f6be1900e73af6de38a002b52385a03f00f394f82200e729fef03502b53488f43702b536a4c438a002b51eb6c83f00f3be1300e728959c35048329fef837016f3488fa38a004831bcec83f01e8b6e62202b52385e2350026021100f6a213048329ff8038a001ce17e28a3f02cc1bcee43103ac0300f50000e72385ea3801ce2895aa38a001ce14aaf83f00f3a81301de011100f58a1100e71eb7923700882385f0385a00e70f00e606008e02102400e713a3dc3f00f396000233003117e2cc3301830200f692130001001eb7374900e712020f0602021c02139f000a1e02173300180a15006000181b00e70eccec3f002213a3fa31001b14abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00b3000ecd8a0150001b13a49c3400430200f6c21300e717e2dc384700e70f00030a100005000100ba041f0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002700000b13a4a433003800002e0114abca02005473001338110017141500010000090c000001430001000200021802060a84000a061000080413040001021a002c4f++unpackRounds 32 302 0xc020718020d06020208a00906e14498e78d4f000c0000a21485e6dc4000180000a207f4ecce4000240ae1f6f24400960000a20bdafdbc05caaec509baa3a20dfdcde701f00096042100a20f00220000c50100a90203032e081f00a804ece9c84400a80000bfa501a183935300cbbe170084e49dd801dafee37100a710cce49544008405cec0d4440800b31e1f00b64e130c020718020d0602021002090c090a07020605fe01037d0f01654adfc0c142000c0000bf0dbf8da84000170000bf03caf8ee40002350dec33400b40000c008a1af9a01aaa2870c89b9d014a1c9f701f000b4049b9de20287a0808401a0dbf4ae310900cc011f0200cf120236160c5f01c718020f02020e097403c40d019404020402044d8cc9f598000c019883e64000db0000180000440000da00002402fde7f74400d203ac94a34000fc12d093841ae8a3ab8400d101ee94ae06f78d92089890a701a4f4a804c3aac505f401d488fde2310200ec0f00ed011500f10b022d060206023619027403f908052a04053b1900010b01a552c1eeef4a021aaaaef00b9283f470035105a8e9f9430117bc79d3fb07e696e68700230000f019eecfaf4801cde584e279d3fb6500fc0000f0d5a6bc3100f4019ccd954402c282d1de61cee2cc750600f00f00f112160300f0041f00f11a02113b00130e13116d060302320c0865081f096ddcdefa79d3fb62015201f4f2fe4000270bdbabc444024ac612002309edb6e340002f14fd9cb81db7c6c580002b12f988e079d3fb0593a99c01a4f4a601adf9a203a1c9fb09edb6e10cf400dd04f1b2f74000b20ca0aed6441000f80c1f0a00fb341e2f00fe14020d0e000b020a059e0767020a022a040402064f113eb6f78232007b00011bfb8ce8310027cf80c631011c17ddbb9422c4ee78011c1098ea844401200000df07ebcdda06bba1b20ef5cbbf03a6ddad01f000ed079ebcab4000f107f5e5b002fa9ae28300d204d78bf44010010b0a1f0301100f010808060224215603641c0202154e0010081407011a0f00c8041d037003fab2a242011fe78bae0008aaa5b682013300001a8c9f9c6d016303002a000c013513d6ecec4edcb103a6ddaf08d0dcba05d6c1d779d3fb06cf80c401b1c3d40fff120126011f12012b061f0018061c26301801300f1502540f0c2985ffdc35038ec6ce010685dbc473027e1691b1864c014b8d13014b0215014b0cf3a0ba0a98d78e0590f1e905d6c1d579d3fb0cf8f5ea06d5a2e303a9b8a301e6cae007989a8c4999c71bfa010109c8c09e4015011d0f16011e0f00171a2b260b04220f032b0000281f0903b2d8983f024c881402300001340daac6f20100670137021501370efde8d20793c8bc06c0d8a701e9cd8b000892ada40892ada300000b80bff20b80bff10002e8afca0b9dcafc1df759010f0f02090e250110041f0111fcffe232011ec414021c0383d1920383d19381011aac11010b04d3b79e04d3b79d00000ea2b58e77ee930102000685dbc20685dbc1000005ede3b005ede3af00000de78be21df31f00f80f1900f92c1f4d04dfaf95c43f01078e1400fae2ece83601a102010ab41402ec0daac78048ae02ec0195f7be4f0106a91302eb000211b21508c70be2ecf047018b0cb694ba48ae03e51cf6e83f020e8b130f9e0002110502ec030109b81403e60be2ecf848af0daadec42f0106941403e70301088e1100f9dfaa280dab0bad94c049ae03e769a9ef3f0107f2f02301f4000109b81401a102010a961400920adfaaa248ae01f401bcc0e14f0107bc1409c4000109040abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f0210ca1402ee000213e01408ca02010a9a1404e209cd8bc848ae01f402b0a3874f0065000107cc1005dc0301090105dc03010ae81401f409b5f338ae0abe8e02e6a4835f0107a41403e8020109f21200faf3d32805dc08c6eaee49ae03e80388f3df4f0107a81401f4fff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0107cc140213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f02108a1402ee000213f01407d002010ad21404e206fff1d848af01f4a6a48d3f0065000107c81000fa01110109ae1200fa02010af814009206c9f0da48af01f4d0d3a93f01079e1403e8030109ee1100faf5abb63801f406a7a0fe48ad04e28e04ebdcbb5f0107821400f2000109c21401a102010af614009205f5abbc48ae01f404f8f4f9005f02f604c4b7f04000fadfc1a63600fa0589f0ca4701f405c5e2fc489d03e80f00fab7c3e93e0210b2000200015401099414002f0211010aac1403e80589f0d248ae00fa05dac2c14f0107c214020501120109d611010a9c1a00fadfc1b4396300fa0f00f906009f02102800fa8e06a589d35f0107d1ea00020100630109e61401a102010ade1400010004c4b8a2575000fa071a020f0602021c0213af000a1e02173300180a15006900181a00fa0f003f8c06b8d29b510025000107d81000010001098e1400faf8d0ee38009b00003604b79fe4444f00fa02020802020a6f0005000100cc041f00010001020046190001020109b0948e06c2938301bf001902f7c28e0150001d038b8afc44003000000c03d5d2944300400000360103f8d0f6020009b0948d09b094e200f3001338110017141500010000090c00000143000100020002061202060a94000a061000080413040001021a002d4f++unpackRounds 32 139 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a612020196030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868308002b0f03b80000c9048afbc80ff7ffc48404002b0601023f002c01002da7fdbf15aaf8cc1eb5ab82b1003095b412020601907704410000320411003301003f15fde1fa1ea2a3be1387c4b000380900392868053003fc02039900003e1990b3be1cb7cf76020046e01f00482602680608020371035607004a02000c05e5cf8640004a00005200004a01fae6ed03f8c2b6800a004a0a1f00ef2c86deff48000c00004c2c97eeea40005408d7fdba058db8b1800050011e0051120268080a0205088300520e000c09fa84b640005200005e07c6aee209a1ede105a684880b9fc9aa01f00900520a02050a4f00a536ba9bb94a000c00005221e4b2b040005a0aad8fbe0c88cebd0191ced8c01600520f01640200540ce0e592470054aab3f1350600580f005910020268095600b406005a079dd1ac4e005a03b0d1840197f18f84005a0412010d0c1f005a39dea2af4c000c00005a1ec0abba40006500005a05f2898a01d5928304b5d5cec01300590f02060c005905d6eaf84400590292c2e17d9fdd7417005a0f01a60001ab02005c01e1b7e04e005b03d9a99504bef9ee84005b129adfb644005f541e0060680a0c02070e020304950062043da9c4a15a000b2fecba1af589c870006f00006309e5f8ac01cef4f20880f7c010efb99601aba6a005f00067381c2e0068640b0c02071202070206a6006c06042a006f00000b2fecba300070000119cedcad3100709a96e40ca183fe0ccfacd802b4c5ca0396ed9404f1007c38012e007f12520c0c020716020b04020206d7008404020241c9d0df7d000c00008616d4fd8a4000180000860000140000991a9ad2de44007a01fac9fc4000ff00008108e19bda4002008d0f008f0a0602500f5a0091060093041e0087041000950b94b1e44400950000adfc04f4d8ef53009517cbbcb044007155d5d630009a07d685cb4400760bb0b2884002009e0f00a0081c009b5011023000030802020241000100140001024498e78d5e000c0683ffe81485e6dc80001801e49dd601cda4b28000241189bf8e01a4f4a60395e8fe0481e9fa05caaec509baa3a20ce6b7c701aaa2870c89b9d004b7aab461cee2cc0009b0948d09b094e20027f40005380001300001001e1202061202060a910006060202020402024e1390++unpackRounds 4 4 0x20406b1c78e61cee3f201aa010400040204f386b606f0001c01a61401960264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020196030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q10:List Round:=FullCountInput.inputs.zip (unpackRounds 32 311 0x1602021702501504c10f1804c0060c13a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5ce08b2d613a4b08002f60ecdc2380f00e531e5dc3f1804bb0605da2d4f1b00f257582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380e00e327cef43f1804ba05cc2f1a0c3e0f00f2090b00980a0de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080f00e30100219eb0166f170b4d05a42f1c02d60f05aa070b00980a0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080b00e30f02a91bdbba321800f2058a2f1b119e0f05ab55180a00980a0a96e34f1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470a00e30f0cff16cb8030180b3b041f1704ba0f00f20e0a00981206b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d41f107197ac0a3013002d0a1f0058de104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2ca1f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290e00e30ad2ec3f180fa204b02f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5210a5eb1dc04b3d4500deb048992380c00e301000898d25f1800f2048a2f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380c00e3010006aafc5f180f8003f02f1b06800f067f55180a00980e03bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380800e30f02a504e7f432180f6b03d82f1604a50f06770e0a00981402ba974f0ccaedcd2900e3f51a057d018de702000006f8c202bab802cd01edd8390b00e201000003d9d86f140f460802040203c46f4700f0edd32f00f0c2ff2900f0018e8900480f0d7eeb02000105bdca01edd6b7000fc38a290d00e002dab63f1900eea01f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380b00de0101f5c24f1800ec03862f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280b00dc0101b0964f1900e9ec1f4605747f9f2f057464eb280574451805820009ed3c1500cd02e5c87fa25003bf64f6280b00db0173be3f1803a302d22f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280900db0100004bfc5f18057202b82f1500e90f009401048d0411057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280700db0f028f33c42118057002a42f1502b90e1f03a10000e90a0a008f163cd33f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f13002d0602040202906f4600e827bf2f00e818af28057c0010fd024701180ddb0000005eca27c297000e18ba280b00da0114a23f1900e8ea1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370b00da010af03f1900e8d01f15055d0c1f039b0001d503039b0e008e0a118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370b00da0106a014025f1502b31201b63f1500e810050202045f03960700e80a008e0a0e8f3e000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370900d90f027fda1a2016038f04019c3f1501cb0a1f00e70e0a008d1009ad3f01cb04c52800d9b3000239002e7d00000012a809b286000e04d2280c00d901a6083f13002d0c02040201882c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370b00d5521f1800e2761f1b00e257582f002b55160a00891803c13f01d3a91900d4411802c204032c05ae03c64402aa0001b4370900d3011e103f1300e0040204025c2c147f000d0d00d30600c50e0205020657002e57580055460a00870c01af3f00f1491800d2231801a90100202413000efc01b23000c556180800d001000c184f140001021202364f00dd0b0600d0081f00434f502700244d100a0084064f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd0e0204021e2c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 466 0x160202170250000d0520086a0c002f0b63018701884001d885182501480603d5d29d026f00a5851a0b590500a5b1120af3011600a5a51003b504100e18049cf1b44f01f927e1fb340e01ca07fff5964f1e70c6f99730105786a0da01cfe89603d5d2a0b00ad18b8b90393001b901179a8496146f2e00480a0602060be4477f2e00010f0caa83018430085081182201360e038b8b8b5f01bdf7c2b93901bdee81c93901bddbc58f5195fa69150d9605deaaac4f0501bda61f01bd9e1a01bd05b9df8c6f88b37bb1a2038b8b8ee00010f7c2c6392d01a70f01b2c2102e01b20c020bd6445f23016d1400113f00187f01803500d87d17210b6e02f7c2c14f01abee81d13901abdbc5b3390bd2040093acef220b0a8f0f10ca0683dd804901ab00018702c9a74096d9600b01a504b5f7be02f7c2c48f0010ee81de39290195159f89c41a5f2c0001020bca42025f2501a00a070202040102797a9f00d077171e011f1202ee81d95f019bdbc5bb3908f002008d9315009004018b9b1319019b8adfbe3f019bb79aac02fa9a9b710173ebd6a802c8ce9b700192049a859c02ec82c703b2ad8e02ee81dc01f30010dbc5c8391d017e0f017013ab913623030b021f04500bb0403500010a1c1a1777782f00c075171b010c1002dbc5c35f05ed0600809b110091060176bf110186f3f7dd39060749c81f018698abe2029fc9f001c2ffedbe018102aad7a202dbc5c68d041e02a0ada8481d01710f015611c4e5c04322018002082f007a0b963d3121046e140b2f14430000777800756a1a01051002a0ada35f09a907007bc71005bd03007b8114166d04007bb913030a0b09017406abd4c45cca807f017901a294ec02a0ada68d10be01fafad44823016b0ff1e2b01a5f2101b80a1f1566fc3c222104451601093f12c475762709b2021a01011201fafacd5f00a7f3f889390169dd002b170001a09d8947044f0b06016a05b1eaa06f88b323888aaf017376b88201fafad27a0010f3f89639220166010ea4f3ee066f21003e0f00770ae63c322103eb06032f0a5404016d6b161900fc0601f3f88f5f0a4a030074e714018200016cd382f935033c0003bedd8457016c0011069b03f1e0d201ea81a15396f201ae82d427e1f912beb34993f001f3f8940dff0ef30001e6abf25720014e01000ce9dbe26f015a09181325020c0ac83b5f02af0a1302a20a012f0fda6d6e201c015506021801e6abeb7f016c00006685170330cceead0149053303d0b3ba4702c30e04014d98a0965396f273d5a801e6abf0df0eb801d38390481c0149a8000bbf84ba0e7f20015906020ac0375f02a80a13029b0c1f0b5d070704001600e90401d3838b5f0069b91b0147971a0650000d5701aad6f1450c38080c014a05dd91c45396f17be5e201d3838eef023908210141010aa3df84146f21014f180a94374f1a03c614112f03c567682c15028902100a01cceebf7f02990600638111028d02006395150c0400004a8f875603c5b302a9a2c603fc9bc19e013b05a1a2802ce0da01cceec4ba0e4b01bb988e481d0133099fe0fc4f20000102120a82365f14013c1c1f02770c013865151200d21a01bb98875f0010aad79d39012ca31b112b53b9803803b60e086204d2acce01bb988c8e062c01aad7aa480d012c0f012d099fe0fe08571702790f013bfa342514085d1a1f02740a00676847003565161200c41c01aad7a300007f005bad19012bf31b10f00fdbec380904da841f012de7a5de01aad7a874061f019ba5b84817012a08a08ce6105f1f02a509e22f1501391a1f013a040b9f6768653b1200cf1a019ba5b35f0fc60183fdfb48005c040129851206fe73a7d538027e0401300b038502cceec2019ba5b6890eb60183fe88480b01280f010b07ace4da47005d001c013409c6343f1404c40f07d71510035f0401360a1200cd180183fe815f0f8e7fd48d38108173a7f938108170fcfc38014ef9faae6f88b3650201260391b0880183fe868f000f7fd49a380b01220f010506c198b004571800350f006509ac343353012f7fd4933f012f73a88138012f6bcc9738003e00012001fab734025ece1902012fef82e67fd4986f000f73a88e380b01200f012205d9a6f4461f012f09922f012f03220f2265662f012a001100c71873a8874f012f6bcc9f380f1c67f1a9380f1c0281c8a801d2f8f988012f09037c01d08fa673a88c7c000f6bccac380b01200f00cc04f8c69c4620012ff8332f14034616132f012e09012b61161100c7166bcca54f0ded67f1b1380ee660e0c53808e5000294e2c401d2f8fb97012809024d9f17012801aaadd66bccaa700af067f1be38130118010004aaffe06f140126041f0ca708de333614036e081f0cc50a012161151000bf1667f1b74f025b020050cd0102340050a91808bf005282a24703750a01257c8f8e67f1bc6b06bc60e0da380b01160f011903edd1fe45140ca30f077d08c42621012563642f003261161000b21c60e03f0aac000050b3170116cf1a089b0054b9a2470250c91801184f94b460e0d86c06a1004dc6be4714011503b2db9c4f0882011a0120b01f1502480f09291110059802003563640061461000be164dc6b94f01913dadd7380115cf1a05600114004f8f0021013801a9e3a143011836deaa4dc6bc6c0680003dade44714011502fcb6d4185f0001001901200890323f14034516020f3f00010008585f60270235011000be123daddd4f019504004fd712018a00004fb31603810001a2f701a4d182488781b7011909053e018bb2f80688c43dade2a0065d003af6e4470c010a0f07f5c8add8064515032d0f040e07f6323414011514020b3f032806110226010326050e00b3143af6dd4f000f36a4bd380048e9002a082265b127022501c5b0cc01c5b0cb820107019cbd863af6e27304060036a4c8471100ff01029eaed60c6f13010d061f005b07e0303314031f12022f010b000520005d290e00ac1036a4c34f0043f31a00fdef002a051e2894f737021b5cca8034010701bcc1a236a4c67002da080f00fb0f0315f699a8144215010a0f005d07c22f3114031412022f0109061100735d5e00005b550d00aa103488f9005f042129fef73700370200fb9b1400010001072e90ba1eb0a95cca8294010401a9a2ce3488fe73000f29ff84380b00fa0f00ef01d393b44215053e041f005e07a82f3114050d0e0b2f010806010459150d00a90e29fefd005f05082895a33704fd020040e114030f00003f70f8ea018fafcf740204a760eb9c29ff82008402212895b0371000f40101b4dc9a5f1401020a1f025e078e2f321402020a1f04030500fe59160c00a30e2895a94f02022385e93800f2871a002000021bcee700000286010152bbb62895ae62041d2385f6380b00f20f00d401998cfe08511301010c1f0101f4121602030f0102020620010a0001fe060c00a3162385ef4f011600003c9116003d021bcf894700210400f2a900003200ff4288e82385f46304151eb79c381000f40181aa9e105f1401020f005c06e22e1441000d0d00f50600e7100202090202087700315b5c59370c00a40e1eb7974f03171bcf913800f3cb1a0020020124003e951001071eb0a93000fb66948e1eb79a6002d9011bcf9e470e00f101006cfed4166f1401000f005b06c02e164106000d1c0202174f001e1007250029001000ff0a0c00a20c1bcf974f003d0214003cd31100110100efb91500010000fb1fc1d432e5cd0000005195f809ebaa1bcf9c03f4000f17e2e0380b00ec0f00a459daa4044113002f040c0204020206a62e9f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea891600f91b99f817e2de62000f14abce380a00eac01f00634b8ce4301900f9068e2d3f190001021f004e595a00000057640b009d0e14abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5ce119bb414abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac4120001020a0204020605f42d9f++unpackRounds 32 441 0x60000000202020266eeaa01a4f4a600f0050028021f002804c3aac508e98f848b00280c04b905dfeb8907ebcdda84050028041f07360412002a0a98d78e089890a70cbdf4e6c0002c44ffd6de1202060eaa9205480000330611003502fa9ae20c829af484003be2fe27003d260e840543003f0000da088cf4bd79d3fb4edcb30efcb5d679d3f901c8b0ae3bd9f209f60046070047120e84070a02057601ae0418004a0000604edcb330004a01e6cae21e9ab179d3fb039bf8cee0004f0700500e84080a02050a7900a40aed93994999c77a00520c9c96fa4999c50291c9f603a9b8a301e6cae004f00e00520f019005019a0500540400600000afa4f987350300570f0058101800590910006b0004b0041b005b04006700005b01e187f42ef49474005c03e5929643005f3fb9f3e04b00630e820a0c02070e020306a50067081a006a0000840392e5e9400069018d8adc02d3ed9b8000684999c703bcef8202ebadd679e4c0e00075d63ab0838a5e00780dfe0b0c02071402090e09b6007b020a860cc3b7bb4a00941eeee40ac5f2d87000175de7b205a2e1f203faee95b0001008cce6cc02a4c9f101c6e2c0c0007c000400870f008a12020de80e0c020716020bbd0b9d02028e041e008f030216e41100903cc4e25de7b26000a205ebd7f83cc4e26baefc018d8ada6e9bf502f700894ac198340400940f00950e0629e81107b3081002d40118d005140e0e00980300a20000970000ad6baefc33001c0acea3ec74b2c36baefca3009d0696d034013cad8d8c3404009e0f009f0a1e00a0121300a01015024e000e8c011376080fa4c68f74b2c553a7c307e4e48474b2c303fe00aa03cdb598400022ec9dd074b2c36400ab01bed6c002a4c9f303ee99ae029cf6fd01f0009e07d09ada430800b63ab0838c4f00bd0803a90de8133200c1120202000d020c098503bd000401a804042f00c90000e353a7c33000c900001701cfe68a4000c800002505eeeb900188fffc028eded835d6c603d5c1993cc4e005ebcbee06fbb8910ff300bd06918eac3cc4e01eeee663d8e8d30e00d8011f0400dc1002060dd0176f01d9180204004501d70a120702fc041f030711a1f8cf4300fc0000e6e7b1c4300017a6d0a201918bfb700024f6ccce4dea9b6500e535d6c605acabb17000fd0895ad963cc4e0018feca3be00e06a91933300bf001100f30f0a00f60a1f025f0dce1b0242065806032e19ad000502190f16eb0616010103010c00010100011603f5c6df4301258fc4aa340100e5c8f0058ff2f170012b0c00da06a5a4f84301054282853300da0183af9b48010601b1c3864314010c010035d0c1d66f011302082e0b1ace1e260117021800000d5e0fea070d05860404128980f36f0e9f0580a9a0199e8873012343a89e30002503d6d5ac43016ca6d0a23007014308b9f33f0e5a188ba574b2c502b9f7a002d7e3b5e0011703a6bce948013f05cbfbc253a7c171de931d0138011f0f013d0f0449be222001420806051515065400160706120f00f2081e014c00016600036e00014b0000170183c2d440014a000165c6bcb201a9b78203a6d0a2b4014a00002d07b3bfb747013f07a9dace188ba573002d03a0ffc405bc9e9984013f04b198be059dde87199e88b301120001491dec9502cb9cdd70014205bda54dea9b60011778f7843020015d011f120162041f01520dbc270c410b06a51204000109020a078f050d00101801730e139999ed6f88b38f017503f090a66f88b170017501b3f8ff40002606b5e5fe6f88b1740174000801930b99849a4f01c60300300009019805b4e39e0188fffa02c8bdbc04e3dc9101ff034f01f9e48802e6a9cf83013626af8a188ba501d9dbd4a327018f318c89b04f16019904020db42c0c6f0b0350160202114f01a5000723035d6b131c0c3a04060216a9ed8b7f020b86a0d830019f5396f4039c828870019f0001b9f3c6d85396f405bf8fd6a4019f00002e04e5d6e548019309d6e4f44300550000310001c30b03abb11a016500019d0001e70305c2c2ea28037b2ce7e73812ac8cdf8304c881c47001b86cc5c9199e8843a89e900a0ffae2f61ccf8d94712a01aa011f01ae12121a01ad04020a060d9a337f00650013ad00120a4f0a00073f0006002001ba081f059432e5ce02adf1807101d10486b19f4301df86fe2401bb06ba88c407c69fc780020b0d0cea9d964f0058000108b60f063001fba2da4e01e8070403ff04bdbad24f015c048cdf8302afc2908001b6c2ea2401b70001e00601c31bfda702f5dbe4703101d92cd4e9c84f1e01e5081f04099a3620250409081f0130022806760f08250000dbe2c90232e5ce5cca8090020d039cc8fa27e1f90496faf6b106021308b1ae984f0206ce0f044b0d01f4000478070f02180f01f2000248939ec501ffa1ab740217b517021702ee91804e069283c2d630018f668ee14dea9d01c2c5f8a039020d011f2e0214060208020d843f7f021b002104580f0b140f1002220006c20010320226121f022ceb1106fb03ada7ad4102540598fc9c4002023008dff4b44f04b8070a023406de9dfa4f0304b60f0da806afe6cc460b6488bb983404b6991b0230a11a023001f3989249020104c2c0be02cff5b38401a40301e7f0889e02e997977002250380a19802bec0a28344022c28dc98d04f3202370d804602071a6f023d0c1f0b4c0e002f0d650009a301a72000010d2701a00a000105c5e2f5028f00ecc11309536ca0ea3504db0009600c04b002bfb2dc4c04dd070e025431c8a93f04dd9f190960060256daa0b63e04819aad84340e0256059380be6f88b101b2b0d202e6a9d1199e866d82d206ff0235d5fab40000554d024d2586c6b002066f320256081f04b4e84e10020f06620016000041021e231f04a42005020213161302029f091bab01ac350063a911380642060a05c5e2fb007f00eecb130259a31805c10003b588a15601070cfa1f092105f2d3da01fea8bf840048b3c9cf30070bc51a0259a11a0259038becb64a070a9d19070a06025a0891e6ae01ea819f8e0282199e8602818ba203e1a2bfb204025704b892c8199e8601929edb0195918205c5e38004ff00090589f0d64148024c8e1f02541202060a42000a003500500802060cd654027f3601fe0e0b0202080502028f08c3a701a8310148a5153701a50e0589f0d1026f00f0dfc1ab3500f1021500e19310035c00012300e1b1120255038187f273a3a84096d9ac025602e8b88a4904b203a194a8430227000b0255a198923f17025503f8dff401e0979b8f022902d783f44401f930abe25396f2670209d69f880589f0d470002f04dfc1b84546023521fbbba21a026f046c04143206770f023ecc5622046a1c182d02321001023f066a00012ca301a40001a1663301911004dfc1b35f0010c4b89b38022bd51b044f011400d1c11204709f17047006022f038bb6e227e1f97e04720a07022d05ebdfa427e1f97f046d0a06022e02ac91a24f04452396a73401da079cf204dfc1b67305b304c4b8a8473c0221c41f00ae1f83f8de1a513a022f0f02c80cba54144120000d1c022f01f71a020202150202021297022a0a1004a69b019c36011799122f0183100204c4b8a16f00010300c7dd140214e51b00f00000b603a2ec9b01a4d18484043d0e021507adfeca4096d77e04420b07021603bbe59009ea867f04330a01e7b889a474a59f640212059890d86f88b31798a50198cbe204c4b8a603f60374000004b79fea663c0206dc1f020f0612390001020602120c9852168f20000d1c0202174f00271402020f1200000f85020101000c95019630020893152c016a1404b79fe3006f01af0000b9ef1601f50103d5d28b006700c980c0b803fc9bbf7802280001c5b0cc500801fc04fe84b602c8ce998f002e049a859c430901fd06fdc6a404cbd67f01fe5396f203c3e48427e1fb4096d901ffa1ad02f001f4068a86e204b79fe88a0010f8d0fa393801ef1c95f7820e5f30000102042f009b984e242f000102080005020400018f0056018d018e40006d8b1529015e0c03f8d0f55f00dc0000b397170010011400b38afb023100a3011500b38d01c5b0ce01c5b0cb005195f8018bb2f801a9e3a101a4d1820af00026000030a9a2c603fc9bc1018fafcf048ab59e049a859e02ec82c727e1fb029fc9f001f9faae02c9a74096d919f0002102c8ce9b47002007c4dcf65cca8201a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401ea81a103a88be803f8d0f80000001cf0000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c8016600010019bab1bc14622d0001020a2f0001020bfe4b42++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ec4010200020205a1cbcc018ffbc209f80018040203f080a66a001d04001e1a0eaa02040000020490002139fbce310026040027080eaa030652002803b684d801aaa2878314002701e49dd602c1c6e88f0027020000000202020266eeaa01a4f4a603ac94a507d1f8e41ccf8d94000044ffd6de1202060eaa0418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ec401df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q10 : Segment.Describes 6 13 1330644130 1417710524 7 (result 6 13 plan6q10).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q10 : Segment.Describes 71 13 1330644130 1417710524 7 (result 71 13 plan71q10).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value10 : ones 6697415 (unionWord (result 6 13 plan6q10).2 (result 71 13 plan71q10).2)=6629343 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual10 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+10))+87))).card=6629343 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=10) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q10 good71q10 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value10
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q11:List Round:=FullCountInput.inputs.zip (unpackRounds 32 198 0x212020f06504100e70a96943f00f3b81316440200f5881100e70ecdb637008713a4ac38a000e706aff23f00f3b213001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f00f3901300e70a96d63502b50bc2e437016f0de49638a002b5058fe63f00f3c01300e706b02511d40a96dc3802b50bc2ec38a0048304b3803f00080590843100e7c2e426048306b0bc3702b50a96e438a004830488be3f00f39e1302b50590a835081605c22708f806b0c239a10c7fbada2f000c88dc2200a204b3c23500e70590ae3701ce05c2f438a00e3d02b9c83f00e703baf8310d5989802600e7b3ca2801ce0590b638a0039b01ed823f000802b9e63101ce03bb9c350d518986280e30b3d229a001ce01c2b43f00ef01eda0310aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f00f2d213039401edc435047602ba9237008803bbaa38a004747e1f0575018de63201ca01c2f6350a9d01edcc37047102ba9838a000e564a22f00ec7eea210ea18e882600e4c2fc2800e4ed19a1054f44d82f00efc01201837f8e25054f018e903700e3c38629a0046b3c842f000b44f621054d64e42503897f9627046b018e9a38a001c426ee2f00073ca02100e2459a2500e264ec2700877f9e28a0054c17e42f00ed8c1208ca3cc625046a45a227054b64f228a000e210bc2f00ed8212001b27b02508bf3cce27008645a8289f02a6000dc03f00edda12001818a62501c427b827024a3cd428a000e208de2f000a0dde21018010fc2507bc18ac2700e227c028a00385031f000708fc2200db0001de8200013206da118425038318b6285700e20f053e0e2401c302f22f02a2049a21038109a025045f0e8a270087118c28a002a15e1f000703902100e004be2500eea81800e00e90289f01c00f0015017e2200e003b42500e004c62701bf09ae284700e00f00030a10001401000102062e012c02181b00e01d00000201001e7f000f00002d01a221001e00035703ba2300370000d204ce247300df0f1800010200413f000601110320421500ecaa18035bc2194800de121f00dc0d00db0e1602d1531b1600010200493f00102311004d0000372411020d4a17008701b0020054581800d5181f1700d32c020f064f000a000900cd0f00c947181000010f00092b12008f011a00c12c120079501800c138121300bb0a1f000a001000b52a02133f000b1c0202174300210c14012935362b00243312060001021f0016090025009a0816006c3202280016141507009102062f000c0c008824062e0027171c2600010300751d1e2900151b100001020d2900290212000a0213000c1002123500010000080c130058121a000c0417004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 214 0x2071a020f503507b30f00fa06d4cf994e01f4ee81a63202eef7c2b23603e8038b8b8447047903d5d29c48ad00fa8c078fe7b95f00090001078e1000faee81c83600faf7c2b83800fa038b8b8c48af00fab59a8f3f010302a0ac3106a6020109b21300faee81d03800faf7c2c239af00fabc9ccd3f01079c1400b700021394140b2702dbc5ba4700faee81da395000fa02082f3802df0f00fac9e8f13e0107f7de2300fafafac03602da03010a9c1302da02dbc5c4485000fa071a2f1802d156532f1600010f003f8e07dd91d1510101ba1400f4f3f8823602ccfafac838009102a0ada4020009b0948d09b094e2e81800ed06122f1700ec2d1f4702c4cced2f02cd011000f9000e890101f7de14114501f3f88a4702c4faface399f07560f00f5b81002f004091a0101f782fe23066b0300fce413075201f3f89248a101d8aad6d23f01d8bb97d43203adcceeb23600ecd383863801d8e6abec39a001d8019ba4e44f03c401aad6f04100ecbb97fa3600eccceeba3801d7d3838c399f02c10f00f40006810001f1801100ebaad7963601d5bb98823802becceec039a000eb7fd3c43f00090000f7ce10065a0400f9a61000fa9e1a00eabb988839a0065773a7b83f00f6d3e2220d8f0300f8f411026e0300f9ae13065501aad7a448a000e96bcbd63f00f5d613001e7fd48635000701047683fdfc3300e89ba5b439a0039d67f0e83f00086bcbf431001a73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f00ef67f18431001a6bcc963500e773a8803700e77fd49638a000e74dc5ea3f00f3a213018867f1a8350ca26bcc9e3700e773a88a38a007383dad8e3f00084dc68831056a60e0c635065167f1b03707386bcca838a002b53af68c3f00083dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f43f00e73af6aa3100e73dadd03500f6b41900e760e0d438a002b53488aa014f000836a4903000e73af6d03500e73dadd83701ce4dc6ba38a002b529feae3f00083488c63100e736a4b63501ce3af6d83700883dad28a000e7012894da4f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b52385a03f00082894f83100e729fef03502b53488f43702b536a4c438a002b51eb6c83f00f3be1300e728959c35048329fef837016f3488fa38a004831bcec83f00081eb6e63102b52385e2350026021200f6a212048329ff8038a001ce17e28a3f00081bcee43102c501001eb74300e72385ea3801ce2895aa38a001ce14aaf83f00f3a81301de011200f58a1000e71eb7923700882385f0385a00e70f00e60e160055002400e713a3dc3f00f39600000243003117e2cc3201820300f692120001001eb7374900e712020f064f000a1310000b1c0202174300170c14006000181b00e70eccec3f00f3a3fa22001a14abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00f38a1300ab001000f59c120042030024abc02100e717e2dc384700e70f00030a10001401000102062e0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002100000a13a4a433003800002e0114abca02005473000638110016141500010000080c000001430001000200021802060a84000a0610000c02042e0001021a002c47++unpackRounds 32 312 0xc020718020d06020208a00906e24498e78d4f000c0000a21485e6dc4000180000a207f4ecce4000240ae1f6f24400960000a20bdafdbe05caaec509baa3a20dfdcde701f00096042100a20f00c808120b8e0403032e081f00a804ece9c84400a80000bf01a183934400cbbe170084e49dd601dafee17100a710cce49544008405cec0d4440800b31e1f00b650130c020718020d0602021002090c090a02fe037d0b0554024adfc0c159000c0000bf0dbf8da84000170000bf03caf8ee40002350de2400f40100c008a1af9c01aaa2870c89b9d014a1c9f701f000b4049b9de20287a0808401a0dbf4ae310900cc0f0300cf120238160c5f01c718020f02020e0902089403c40502cc04020402044d8cc9f59e000c019883e64000db00001804c3aac54000da00002402fde7f74400d203ac94a54000d900002012d093841ae8a3ab8000d101ee94ae06f78d92089890a7c400dc04c3aac34000b50488fde2400300ec0f00ed011500f10c0336060206023819027203fa080502024a06583b1700010704e852c1eeef4e021aaaaef00b9283f4700107a8e9f9340117bc79d3fb07e696e403a1c9f9c700f019eecfaf4801cde584e279d3fb6500fc0000f0d5a6bc3100f4019ccd954402c282d1de61cee2cc750600f00f00f112160300f0041f00f11a02113b066f04116e060302320c0866081f161edcdefa79d3fb02fa9ae201f4f2fee200270bdbabc44402470593a99e43002fda14fd9cb81db7c6c593002b12f988e079d3fb0593a99c01a4f4a601adf9a203a1c9fb09edb6e307ebcddc04f1b2f714f400b20ca0aed6441100f80f0a00fb361e2f00fe12040102000d020c079e0768020b022a0402083f113fb6f78232007c00011bfb8ce831002700015a00010200011c17ddbb9422c4eed584002b1098ea844301200000f907ebcdda06bba1b20ef5cbbfc000ed90079ebcab79d3fb8300f107f5e5ae02fa9ae48000d204d78bf44010010c0c012f011109024808060226215e03651a020202155e000f0a1312011b061f00bb0404200120fab2a2330120e78bae0008aaa5b406c0d8a5c20134001a8c9f9c5a01600a98d78e47080132138890b803a6ddad08d0dcbacf010ffb06cf80c404da8dc7068bd19cd2120126011f11012b081f005806041a26401801300f1402550f0c2985ffdc36038ec6ce230147c00685dbbf0000700147861901470014014702150147178bf7c80590f1e905d6c1d779d3f90cf8f5ea06d5a2e303a9b8a301e6cae007989a8c4999c717f9010103a6ddaf4019011d0f15011e0f010a1a2b2704220a01580e0296081f0903b2d8983f035688140227010134f2000100490134021501341691b18e06c0d8a701e9cd8d020892ada40892ada300000b80bff20b80bff10002e8afca01d1d2d119f65d010f0f02090e250110041f0111fcffe232011ec414021c0383d1920383d19381011aac11010b04d3b79e04d3b79d830115c6fa0001020685dbc20685dbc1000005ede3b005ede3af000077ee940cef9dce11f01f00f80f1900f92c1f4c06d301af953f02ec0101078e1000fae2ece83601a003010ab41302ec0daac78048ae02ec0195f7be4f0106a91302eb010211b21408c70be2ecf047018b0cb694ba48ae03e51cf6e83f00090ac68b310f9e0102110402ec040109b81303e60be2ecf848ae01f205dec43f00f9cd8b2210b5011401088e1000f9dfaa280dab0bad94c049ae03e769a9ef3f000909b5f2f04100f1010109b81301a003010a961300920adfaaa248ae07d001bcc0e14f00fa000107bc1009bb010109030abe09cd8bc04801f40ac68c9c48ae04e201e4a2dd4f0009000107ca1002ee000213e01408ca03010a9a1304e209cd8bc848ae01f402b0a3874f0009000107cc1005dc0401090005dc04010ae81301f409b5f338af0abe02e6a4834f0107a41403e8030109f21100faf3d32805dc08c6eaee49ae07d00388f3df4f0107a81401f4fff1c83602ee07cbf1fa4703e807f3d3fc48ae01f403bae9a14f0107cc140213cc1800fafff1d038018b07cbf28048ae04e203eab1e14f031a8a1401eb000213f01407d003010ad21304e206fff1d848ae06d604a6a48d4f0009000210c81000fa01120109ae1100fa03010af813009206c9f0da48af01f4d0d3a93f00fa0001079e1003e8040109ee1000faf5abb63801f406a7a0fe489d04e20f00faebdcbb3e01f4dfc1823201eb010109c21301a003010af613009205f5abbc48a901f4011f00fa04f8f4f940000904c4b7f04100fadfc1a63600fa0589f0ca4701f405c5e2fc48ad03e88e05b7c3e95f00fa000107b2100011011001099413002f0212010aac1303e80589f0d248ae00fa05dac2c14f0103000107c210020501130109d610010a9c1a00fadfc1b4396300fa0f00f90e16005d002a00faa589d33f0107d1ea0000020100730109e61301a003010ade1300010004c4b8a2575000fa071a020f065f000a1310000b1c0202174300170c14006900181f00fa8e06b8d29d5f0107d81400010101098e1300faf8d0ee38009b00003604b79fe4444f00fa02020802020a6f001401000102062e000106003a001900010f003f8c06c2938351000902f7c28e000161001c038b8afc43002a00000b03d5d2944300400010002503f8d0f6020009b0948d09b094e2e3000638110016141500010000080c00000143000100020002061202060a94000a0610000c02042e0001021a002d47++unpackRounds 32 139 0x4000002020204bb8a8f09ae90c6e0001e0c02790411002001bec0d844002401a612020198030281002b04f386b506b1c78e8b0c002b0baceabc07e0ac878f04002b041f002b09bceddf0d89ac948704002b021f002b11c383a2099eece08b08008106b9e4850df6c4ed8f08002b041f002b07c6b2aa05f9b8848704002b021f002b10d5e68c14e8b7fe8b08002b1bf6db9d0395fbdd8f10005622f4bbb303e7e4b88f08002b041f002b08958e960788f388870c002a27a1e59159fea57f0900560f002b2a84eebd02898b868308002b0f03b80000c9048afbc80ff7ffc48404002b0601023f002c01002da7fdbf15aaf8cc1eb5ab82b1003095b412020601927704410000320411003301003f15fde1fa1ea2a3be1387c4b00038090039286a053003fc02039900003e1990b3be1cb7cf76020046e01f004826026a0608020371035607004a02000c05e5cf8640004a00005200004a01fae6ed03f8c2b6800a004a0a1f00ef2c86deff48000c00004c2c97eeea40005408d7fdba058db8b1800050011e005112026a080a0205088300520e000c09fa84b640005200005e07c6aee209a1ede105a684880b9fc9aa01f00900520a02050a4f00a536ba9bb94a000c00005221e4b2b040005a0aad8fbe0c88cebd0191ced8c01600520f01640200540ce0e592470054aab3f1350600580f00591002026a095600b406005a079dd1ac4e005a03b0d1840197f18f84005a0412010d0c1f005a39dea2af4c000c00005a1ec0abba40006500005a05f2898a01d5928304b5d5cec01300590f02060c005905d6eaf84400590292c2e17d9fdd7417005a0f01a60001ab02005c01e1b7e04e005b03d9a99504bef9ee84005b129adfb644005f541e00606a0a0c02070e020304950062043da9c4a15a000b2fecba1af589c870006f00006309e5f8ac01cef4f20880f7c010efb99601aba6a005f00067381c2e0068660b0c02071202070206a6006c06042a006f00000b2fecba300070000119cedcad3100709a96e40ca183fe0ccfacd802b4c5ca0396ed9404f1007c38012e007f12540c0c020716020b04020206d7008404020241c9d0df7d000c00008616d4fd8a4000180000860000140001331a9ad2de44007a01fac9fc4000ff00008108e19bda4002008d0f008f0a0602520f5a0091060093041e0087041000950b94b1e44400950000adf4d8ef35009517cbbcb044007155d5d630009a07d685cb4400760bb0b2884001009e011f00a0081c009b5211023000030802020241000100140001024498e78d5e000c0683ffe81485e6dc80001801e49dd601cda4b28000241189bf8e01a4f4a60395e8fc0481e9fc05caaec509baa3a20ce6b7c701aaa2870c89b9d004b7aab461cee2cc0009b0948d09b094e226f4000638000001410001001e1202061202060a90000606020202040202501390++unpackRounds 4 4 0x20406b1c78e61cee3f201ac010400040204f386b606f0001c01a61401980264001e02e1aabe0291dbf882001d04000002020231988b05a49ec201bec0d861cee2cc0001a612020198030efc)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q11:List Round:=FullCountInput.inputs.zip (unpackRounds 32 313 0x1602021702501504c10f1804c0060e13a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5ce08b2d613a4b08002f60ecdc2380f00e531e5dc3f1804bb0605dc2d4f1b00f257582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380e00e327cef43f1804ba05ce2f1a0c3e0f00f2090b00980c0de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080f00e30100219eb016027f1605ab05a62f1c02d60f05aa070b00980c0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080b00e30f02a91bdbba321800f2058c2f1b0b430f05ab55180a00980c0a96e34f1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470a00e30f0cff16cb8030140120101f00f2f2101604ba0f00f20e0a00981406b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d41f107197ac0a3013002d081f00f2e0104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380e00e30e8e9a3f1900f2cc1f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290e00e30ad2ec3f180fa204b22f1a03c80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5210a5eb1dc04b3d4500deb048992380b00e30100000898d26f1800f204882f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380b00e301000006aafc6f180f8003ee2f1b06800f067f55180a00981003bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380800e30f02a504e7f432180f6b03da2f1504a50e1f06770e0a00981602ba974f0ccaedcd2900e3f51a057d018de700020006f8c202bab802cd01edd8390c00e2010003d9d85f140f460602040203c66f4700f0edd32f00f0c2ff2900f0018e8900480f0d7ee900010005bdca01edd6b7000fc38a290900e0a21f091fb6111900eea01f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380900de0f00ecf5c2201800ec03862f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280900dc0f08d0b096201900e9ec1f4605747f9f2f057464eb280574451805820009ed3c1500cd02e5c87fa25003bf64f6280a00db010073be4f1803a302d22f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280700db0f02904bfc2118057202b82f1608ff0f048a57582611057245a72f0a5d3ccd2808fe27180803188129000bc1aa45ac4009123cda280700db0f028f33c42118057002a62f1a02b90f1600e90402183cd35f097727b92800db0118a3014700cd10d92700088d8e3cd840000e27c4280800da9000000022b40e7f1500e8040202924f4600e827bf2f00e818af28057c10fd023801180ddb0000005eca27c297000e18ba280a00da010014a24f1900e8ea1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370a00da01000af04f1900e8d01f15055d0c020502065f01d503039b0e008e0a118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370a00da010006a0145f1502b6120201b64f1e00e80f00e455150a008e0a0e8f3f000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370800d9c61f009dda1a2016038f02019c3f1501cb0a1f00e70e0a008d1209ad3f01cb04c52800d9b3000239002e7d00000012a809b286000e04d2280c00d901a6083f13002d0a020402018a2c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370b00d5521f1800e2781f1400e20f031805082000eb00002b55150a00891a03c13f01d3a91900d4411802c204002a05b003c64402aa0001b4370a00d31c102f1400010204025e2c146f000d0d00d30600c5100502024702fa0057580055560a00870a01af3f00f1491800d2231801a90100202413000efc01b23000c556180700d00100000c185f13000102120204345f00dd0b0600d0081f00434f502700244d100a0084084f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd0c020402202c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 452 0x160202170250000d052008590c1f0b50018701884101d385182501430603d5d29d026f00a0851a0b450500a0b102220286a8d0d93803ae01100e0008b6f6d04f01f5029fc9f0430d01c60889a8a401c6f9978f103f86a0da5396f27cd1a403d5d2a0d00010038b8b90482f01b60100179a8496147f2e01c3060206020be4477f2e00010f0c98830184300842811822013310038b8b8b5f01baf7c2b93901baee81c93901ba028aaf97018bb2fa88120d7f07fdf49c4f0501ba9b1f01bac527e1fb05e1c1886f88b37bb1a2038b8b8e03fa0010f7c2c6392d01a40f01afc2102e01af0a020bd8445f22016a16002f146b7f01803700d57d17220b5af7c2c13f01a8ee81d13901a8dbc5b3024900af01cf96f747080a7e0f10b908a3a6f04a018702c9a74096d9600e01a204ddd9ba02f7c2c48f0010ee81de39290192159f89c41a5f2c0001020bca42025f24019d0c092f0612797a2200cd77171e011c1202ee81d95f0198dbc5bb3908e402008a9315017a0001a9e4a357170198aaa9ae01b79aac02fa9a9bbf0173ebd6a602c8ce9970018f049a859c02ec82c727e1fb03da8f8a02ee81dc04f30010dbc5c8391d017b0f016d13ab913603060c1d13830bb0403f2209ae0d1f001577782300bd75171b01091002dbc5c35f05e606007d9b11008e060173bf110183a2e1e53907073ebf1f018308b7f5d201c2ffed8a01017f02d2b99e02dbc5c68f041b02a0ada8481d016f0f017211c4e5c04321017e02082f007a0b963d3223046a0f188e00777800755b1a01031002a0ada35f099f070079c71005b70300798100241774019595c14703050c06017007889ec44f01017b01c9f6e802a0ada68f10b901fafad44823016a0ff1e2b01a5f20017a0a1f017afc3c232104411601093f160875762709aa021a01001401fafacd5f00a6f3f889390168dd002b170004b3f837044b0b06016906dbcdc26f88b323888aaf017276b88401fafad27a0010f3f896392301650ea4f3ec065f220177041f02c7e83c2121013706032f0a5004016c6b161900fb0801f3f88f5f0a460300730416af0210016bd382f901450ee3bebd28016b0b06950e016b01c8be8c01ea81a15396f201ae82d427e1fb12beb14993f001f3f8940df30ef00001e6abf25721014c010ce9dbe25f0158002201550c0aca3b4f02a90a13029c081f08de6d6e211c015304021a01e6abeb7f016a00006485170329cceead0149052d2be8873702be0d04014b1182b15396f473d5a801e6abf0df0ebb01d38390481d0145010bbf84ba0e6f20015504020ac2375f02a30a1513d90f0001006b281600e50401d3838b5f0065b91b0143971a064f000d561ad9da350c38080901470589fad05396f428cef001d3838eef023808210140010aa3df84146f20014e18020a94375f1903c616132f014d08014865151411450c01cceebf5f02990600628111028d02006295150c07000041a3f05603c802a9a2c603fc9bc18b013b04d08c882ce0da01cceec4bd0e5501bb988e481d0134099fe0fc4f20000102100a84365f14013d1c1f02780c013965151200d31a01bb98875f0010aad79d39012da31b113402cdb3380289040a086903addbcc01bb988c8f062f01aad7aa480d012c0f012d099fe037110d001e04ddfa342f1408601a022f013a0a00676846003565161200d11a01aad7a300007f005bad19012bf31b10f87fd3e33804e1060130b01e013003ba9eda01aad7a8830622019ba5b84817012d08a08ce6105f1e02a80409e03f1e013c0f0ba86768653b1200d21a019ba5b35f0fce0183fdfb48005f04012c8512070173a7d5380282070130cd1e038904929f8e019ba5b6850ebb0183fe88480b01280f010b07ace4da470838001c013409c6343f1504c40202153f04ea0501360a1200cd180183fe815f0f937fd48d38108673a7f938108638e6a5380152f9faae6f88b36106012a0285fd900183fe868f000f7fd49a380b01220f010506c198b047002b001c012d09ac343f53012f7fd4933f012f73a88138012f6bcc9738003e00012001fab734025ec91d012fef82e67fd4986d000f73a88e380b01200f012105d9a6f4461f012f09942f012f03220f2765662f012a001100c71a73a8874f012f6bcc9f380f2167f1a9380f210281c8a801d2f8f98809012f8201d08fa673a88c8f000f6bccac380b01200f00cc04f8c69c4620012ffa332f1400fb16132f0df809012b61161100c7186bcca54f0df267f1b1380eeb60e0c53808ea000294e2c401d2f8fb9701280a02498401aaadd66bccaa8a0af567f1be381401180104aaffe00a6f1507c50f0125e033261403721a1f01280006b606012161151000bf1867f1b74f025b020050cd0102340050a91808c4005282a24703760d01217c8f8e67f1bc6806c160e0da380b01160f011803edd1fe45140ca80f034c08c62621012563642f003261161000bf1660e03f0ab1000050b3170116cf1a0034030116ad13013b0215011b01979bb660e0d87e06a6004dc6be4714011903b2db9c4f08870119012408aa2f15024e0f092e1110067702003563640061461000c2164dc6b94f01973dadd7380119cf1a0565011400538f5195f841013aa4d18235011a01fc8ef64dc6bc7c0681003dade44714011702fcb6d4185f0001001901220890323f140347180f2f014e0300485f60250237011000c0123daddd4f0246040051d712023b000051b31603820001a3ae8a48878187011efa018bb2f801a9e3a101afebe63dade201fc065c003af6e4470c010a0f07f4c8add8064514032c0f040e07f63235170115020d2f01145d5e230325050e00b3163af6dd4f000f36a4bd380048e9002a082165b127011dc5b0cc01c5b0cb730106019cbd883af6e27304050036a4c8471200ff029eaed40c5f14010d0f005a07e2303314031e1202020b025f051f005d2a0e00ac1036a4c34f0043f31a00fdef002a051d2894f737021b03010501bcc1a236a4c67402d9080e00fa0f00ac01f699a814521401090f005d07c22f32140313141f01090005145d5e00005b580d00a9103488f9005f042029fef73700360200fa9b1400010001060fe0905cca82640106588cd63488fe66000f29ff84380b00fa0f00bd01d393b44215030e0a1f005f07a82f311402dc0e0b2f010806010459150d00a91029fefd005f05082895a33704fd020040e114030f00003f70f8ea018fafcf74020460eb9e29ff82007502212895b0371100f401b4dc984f140102081f015f07902f321402020a1f04030500fe59160c00a3102895a94f02022385e93800f2871a002000021bcee7560101fa1eb0a952bbb62895aea1041d2385f6380e00f2010001998cfe087f1301010a1f0101f6121602030f0102020620010a0001fe060c00a3182385ef4f011600003c9116003d021bcf894700210400f2a900003200ff4288e82385f46304151eb79c381000f40181aa9e105f16010302020406e42e147f000d0d00f50600e7100202090202087700315b5c59370c00a4101eb7974f03171bcf913800f3cb1a0020020124003e951001071eb0a93000fb66948e1eb79a6002d9011bcf9e470e00f101006cfed4166f16012f040c0206c22e167f06000d1c0202174f001e100702020204007500ff0a0c00a20e1bcf974f003d0214003cd31100110100efb91500010000fb1fc1d432e5cd0000005195f809ebaa1bcf9c03f4000f17e2e0380b00ec0f00a459daa4044114002f0c0204020206a82e8f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea891600f91b99f817e2de62000f14abce380a00eac01f00634b8ce4301900f906902d3f190001021f004e595a00000057640b009d1014abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5ce119bb414abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac412000102080204020605f62d9f++unpackRounds 32 440 0x60000000202020266eeaa01a4f4a600f0050028021f002804c3aac508e98f848b00280c04b905dfeb8907ebcdda8405002804022f00290411002a0a98d78e089890a70cbdf4b008f744ffd6de1202060eac04a3070d0614003502fa9ae20c829af484003be2fe27003d260e860543003f0000da088cf4bd79d3fb4edcb30efcb5d679d3fb01c8b0b03bd9f209f60046080047120e86070a02057501ae0418004a00000b4edcb330004a0000551e9aaf79d3fb039bf8cea0004f0800500e86080a02050a7800a40aed93994999c77a00520c9c96fa4999c70291c9f803a9b8a301e6cae004f01200520f00530402260119020060f41300afa4f985350400570f005810170059000b22081004b0041b005b0000679b13005b01e187f62ef49474005c03e5929643005f3fb9f3e04b00630e840a0c02070e020306a50067081a006a00000c0392e5e940006900007802d3ed994000684999c703bcef8202ebadd679e4c0e00075d63ab0838a5e00780e800b0c02071402090ea608bb030a830cc3b7bb4a000b1eeee40ac5f2d87000175de7b405a2e1f203faee95b0001008cce6cc40007201c6e2c240007c000500870f008a12020dea0e0c020716020bbc05058a041f008f0302160200903cc4e05de7b46baefc90001905ebd7f83cc4e06baefe018d8ada6e9bf502f400894ac198340400940f00950e0790ea1107b3081002d40118ce0507640e00980000a28a1200970000ad6baefc33001c0acea3ec74b2c56baefea3009d0696d034013cad8d8c3404009e0f009f0a1e00a0121300a01015024e010e8b000897080fa4c68f74b2c553a7c307e4e48474b2c503fe00aa03cdb598400022ec9dd034009f8ededa01bed6c002a4c9f303ee99ae029cf6fd04f0009e07d09ada430800b63ab0838c4f00bd0803a90dea133200c1120202000d020c09020206b50501a804042f00c900000b53a7c33000c900001701cfe68c4000c800002505eeeb904300c1028ededa35d6c603d5c1993cc4e005ebcbee06fbb89107f000bd06918eac3cc4e01eeee463d8ead30f00d835d0c1d44f00dc021002060dd2177e01d9180204004501d70a120702fc041f030611a1f8cf4300fc0000e6e7b1c4300017a6d0a401918bfb700024f6ccce4dea9d6500e535d6c605acabb17000fd0895ad963cc4e0018feca3be00e06a91950188fffc731100f30f0a00f60a1f025e0dd01b0242065606032e0674000102190f06300a010104090c00010100011603f5c6df4301258fc4aa340100e5c8f2058ff2f17003012b9e06a5a4f85f01054282853300da0183af9b48010601b1c33316010c0135d0c1d65f0113021e09530dd01e36011702182e14f0000929010571000d011c060406128980f37f0e9b0580a9a0430e9083c2d643a89e60002503d6d5ac430119a6d0a43007014308b9f3c8199e86188ba574b2c502b9f7a002d7e3b506ff011703a6bce948013c05cbfbc253a7c371de86a31c01380f013dae100c013d0a060dc0225f014208136015160613001b12114e08022f014c00000c00036900014b000b2783c2d631014a000165c6bcb234141aa6d0a431014a00002d07b3bfb747013f07a9dace43019700002a03a0ffc405bc9e9983013f04b198be059dde878301129a0596f78852016d0188fffa05bda570011aa043a89e35cee67220015d011f110162061f005b0a0db4270c510b06a718000302090c6f016c050621180da40e139999ed6f88b38f017503f090a66f88b370017501b3f8ff40002606b5e5fe6f88b3740174000801930b99849a4f01c203037b0a019406bde39802c8bdbc04e3dc91ce034f01f9e48843013a8812013a26af8a188ba502cb9cdd04a4f8b2e027018d318c89b04f0d01970f018e0db42c0c4703501c1e09c0111a01a3000922035d6b141b09e20406020216a9ed8b5396f20186a0d800ff019d0013729c828a30019d0001b7f3c6d85396f205bf8fd8a4019d00002e04e5d6e548019109d6e4f443005100002d0301be0c03a8a803ebaaf85a01e70005c2c2ea27037c2ce7e76f88b368014a4dea9d0785f4806cc5c9199e8643a8a001f0038e4dea9d02c8cd941ccf8d94b02a01ac011f01b012121901af04020a06020d9a338f00640013ad00110a480c00093f015b0001201f05eb0f059632e5ce02adf1807201d30486b19f4301e186fe2401bd06ba88c607c69fc780020b070cea9d964f0055000408b00f06320294c0e04b01ea09040004bdba3e1146a1048cdf83500024af89e83101b7c2ea21015b0001e20601c41bfda73001c5dc85b6313101db2cd4e9c84f1d01e70f023d0d9a3631250409081f0133021900010f0170021e01fec90032e5d05cca8081020f039cc8fa27e1fb0496faf8b106021508b1ae984f050fe50f044a06f7bc804a047b080e021702e1eff84f024704041a82130216b3160216d105edd8d80183c2d401a9b782668ee14dea9d04fe068202d4e4d44039020b011f2d021206020802060d803f8f021900210459140204010d1000000d02020a0708ef320472121f022aed110b8303ada7ad4100210598fc9e4002022e08dff4b44f04af0a07022f04defccc4f0104b10f0d7606afe6cc44020400023349b0c43204b2b11a0234f21a023403d599a44a020404c2c0be02cff5b56f88b1b001a50001eaf0889e02e9979770022a0380a19802939ec504d1dee8c344023028dc98d04f32023b0d804602071a6f02400500191e1e130b3e0e0005020401027f2b04a60f01a4081e00f0e2f501024000f0c11200fd6ca0ea3504d10d0b708401d0aaa85e04d7080e025001d9c9be4f04d6f419095c060b6e04e5b29e4e027e040478000e024e079e92a601b2b0d402e6a9d1199e866d82d203ff01fe01f2cb8863afac000005c5e380d44902412586c6b00206127f300249081f05550ce64e020f0662000a13100019041f049b18022f06ea0206ec01ab01ac450060a91038086e060c00004f00e8cb120252a31805c004c4b7f14701070c9f1f092205f2d3da01fea8bf8002575ed0d033070df91902570804af03eab9b04e070cf918070c06025906a399b85396f47e028102818ba203e1a2bf82040256029aad84029de5c48f0257929edb019591827000090589f0d64149024e0f025602060a32000a003502510602060cd853027f020102152f043b08052f06bb00000ba701a831014ca5140001082b01a80e0589f0d15f06ca0104dfc1ab5400f30204c4b89356036300012300e4b1120258038187f273a3a84096d9ab02598686da3e04b603a194a84002294096d7300b025807e5b8de4f1802588cedf83f022d02d783f44401fc30abe25396f24096d9199e8601bd81820589f0d405f7002e04dfc1b8453b02398e1f00b921fbbba2180266047104142c023a041f01ff0ccc563602421e182d02361001020502046f04e0a301a401a1583301951204dfc1b35f0010c4b89b38022fd51b0454011400d5c1120472841a047206023004a985b2029fc9f28e04720a07022e08affff04096d77f046d0b05022e03a0b6c24f02302396a73401d7079cf204dfc1b67303b004c4b8a8473c0222c41f00ae1f83f8de18510041082e00ac0f02c80cbc54144120000d1c022f01f81a0202021502021487022b0a1102a49b019c36007699122f0184100404c4b8a16f00010300c8dd140215e51b00f10000b701fe9b9901f9fab084043e0b0202160897cb924f003000043f0b06021503c898bc02fa9a998f043004b889a474a59f7d021203eed9d86f88b31798a50198cbe204c4b8a603fa0374000004b79fea663c0206dc1f020f0612000106320205120c9a52165f20000d1c0202174f00270503720000113000170811000c95019630007293152c016a1404b79fe3000001029f00b9ef1701f50103d5d28b5700010001fbdb89018fafcd0001c5b0cc01c5b0cb03f70801fc0c93d43f002f049a859c02ec82c7830901fb0496bbd201ea819f5396f203c3e48427e1fb4096d901ffa1ad0aff01f1039eb0bc04b79fe88e0010f8d0fa393801eb1c95f7820e5f2f000102042f009b984e252e0001020a000702060003029f0056018d018e40006d8b1529015a0c03f8d0f55f00d80000af97170010011400af8afb0231009f010001b291c101c5b0c9005195f8018bb2f801a9e3a101a4d1820bf5002300002da9a2c603fc9bc1018fafcf0008a4baba02ec82c527e1fb029fc9f001f9faae02c9a74096d916f0002102c8ce9b47002007ce908601a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401ea81a15396f202d4f4f603f8d0f80000001cf3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c65600010019bab1bc14632c0001020a2f0001020bfe4b43++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78e61cee3f20ec6010200020205a1cbcc018ffbc209f80018040203f080a66a001d04001e1a0eac02040000020490002139fbce310026040027080eac030652002803b684d801aaa2878314002701e49dd602c1c6e88f0027020000000202020266eeaa01a4f4a603ac94a507d1f8e41ccf8d94000044ffd6de1202060eac0418fc++unpackRounds 4 2 0x206b1c7500f000d000206b1c78e61cee3f20ec601df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q11 : Segment.Describes 6 13 1330644130 1417710524 8 (result 6 13 plan6q11).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q11 : Segment.Describes 71 13 1330644130 1417710524 8 (result 71 13 plan71q11).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value11 : ones 6697415 (unionWord (result 6 13 plan6q11).2 (result 71 13 plan71q11).2)=6665725 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual11 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+11))+87))).card=6665725 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=11) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q11 good71q11 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value11
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
def plan6q12:List Round:=FullCountInput.inputs.zip (unpackRounds 32 200 0x1160f0602504100e70a96943f00f3b81301de011100f5881100e70ecdb637008713a4ac38a000e706aff23f00e70a96b231001d0bc2dc350e590de4903700870ecdbc38a002b505c2a23f000906b0903100e70a96d63502b50bc2e437016f0de49638a002b5058fe63f00f3c01300e706b02511d40a96dc3802b50bc2ec38a002b504b3803f02b50590843100e7c2e426048306b0bc3702b50a96e438a004830488be3f00f39e1302b50590a835081605c22708f806b0c239a10c7fbada2f000c88dc22048204b3c23500e70590270b9905c2f439a001ce02b9c63f000903baf8310d5989802600e7b3ca2801ce0590b638a0039b01ed823f00e702b9e63101ce03bb9c350d518986280e30b3d229a10c6fc2b42f09c901eda0310aaa02ba8a3500e703bba43701cd04898e38a00479018dc83f00f2d213039401edc435047602ba9237008803bbaa38a004747ece2f00e6018de63101ca01c2f6350a9d01edcc37047102ba9838a000e564a22f02707eea2100100001e48a1300e4c2fe2800e4ed19a1054f44d82f00efc012046d7f8e25054f018e923700e3c38629a0046b3c842f000844f621054d64e42503897f9627046b018e9a38a001c426ee2f062d3ca22100e2459a2500e264ec2700877f9e28a0054c17e42f0390278c2108ca3cc625046a45a227054b64f228a000e210bc2f00ed8212001b27b02508bf3cce27008645a828a002a60dc02f00edda1200e218a62501c427b827024a3cd428a000e208de2f000a0dde2106fc10fc2507bc0118ae3600e227c0289f03850003fc3f00e208fc00000251002e0e8200014206da118425038318b6284900e20f0d053e0f2400e202f02f00e9049a21038109a025045f0e8a270087118c28a000e15e1f00e103902100e004be2500eea81800e00e90289f01c00f038c017e2200e003b42500e004c62701bf09ae284700e00a02020a4f000500041d0500b30418012c02181a00e0021f2f00071e11000f00002d01a221002400035703ba0033027f0104ce367300df0f1800010200413f00e6020320421500ecaa18035bc2194700de0116040d4f000a04152000dc0500db040c2502d1531b1600010200493f00102311004d0000372411020d4a17008701b0020156581700d518022f1700d32c0f063f000a000a00cd0f00c947181000010f00092b12000e0101360600c12c120079500228000738111200bb0a1f000a001100b52a132f000c1a0202174400840a14012935362b00243312060001021f0016090025009a0816006c32022800161415070091061f000c0d008824062e0027151a2600010300751d1e2900151b100001020d2900290212000a0213000c1002123500010000080c130058121a000b040226004c1b042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 214 0x706160f06503907c50f00fddbc4f23e01faee81a63202f7f7c2b23603f4038b8b8447048503d5d29c48ac00fd8c1f03f402a0ac3006c000010a0111ab000219ca1500fdf7c2ba3800fd038b8b8c48b200fdfaf9fe3f02b102a0ac3106af000219b41500fdee81d23800fdf7c2c239b200fdf3f7c03f010a9c14096d0002199414004b03010dbc1300fdee81da394f00fd02082f3a02e50f00fd8d01e6ab9c5e010af7de2300fdfafac03602dd03010d9c1302dd02dbc5c4484f00fd07062f1802d458552f1700010f00428e09b0948b01d382ba9001e0e6abba3200f4f3f8823602ccfafac838009102a0ada40209b0948d09b0948cd81800ed06122f1800ec2d1f46049c01ccedee4f0a0f0000f9da1000ece6abde36114501f3f88a4702c4faface39a0092401bb97b600026f00f98e12092201d382fe45066b0300fce413075201f3f89248a101d8aad6d23f000abb97d43203adcceeb23600ecd383863801d8e6abec39a002c3019ba4e44f001b01aad6f04100ecbb97fa3600eccceeba3801d7d3838c399f02c10f00f4b01000eb9ba5803200ebaad7963601d5bb98823802becceec039a00ade7fd3c23f00f483fdce32065a0400f9a61000fa9e1a00eabb988839a0065773a7b83f04927fd3e23102cb0300f8f411026e0300f9ae13065501aad7a448a000e96bcbd63f00f5d613001e7fd48635000701047683fdfc3300e89ba5b439a0039d67f0e83f00236bcbf43101cf73a7fa3502b67fd48e37033d0183fe8248a000e760e0843f027867f1843100100001eb981300e773a8823700e77fd49638a00ca24dc5ea3f00f3a2130bbb67f1a8350ca26bcca03700e773a88a38a007383dad2f00e70000f38810056a60e0c635065167f1b03707386bcca838a0081f3af68c3f00093dad2100e74dc6ac3601ce60e0ce37008867f1b838a000e736a3f43f00ab3af6aa3100e73dadd03500f6b41900e760e0d438a001ce3488aa3f001936a4903100e73af6d03500e73dadd83701ce4dc6ba38a002b529feac3f00093488c63100e736a4b63501ce3af6d83700883dad28a000e7002894d84f00e729fecc31039c3488ec3500f6be1900e73af6de38a002b523859e3f01ce2894f83100e729fef03502b53488f43702b536a4c4389f02b5021eb6c64f00092385be3100e728959c35048329fef837016f3488fa389f0483021bcec600026f00f3b6e62002b52385e2350026021200f6a212048329ff80389f01ce0217e2884f00091bcee43102c501001eb74300e72385ea3801ce2895aa38a001ce14aaf83f00f017e2a83102c50300f58a1000e71eb7923700882385f0384900e7040d2f000a04152000e70500e60415008e02102400e713a3dc3f00f39600000243003117e2cc3201820300f692120001001eb7374800e701160f064f000a1310000c1a0202174400ae0a14006000181b00e70eccec3f00f3a3fa2200e714abba3501ce17e2d437009100002e1bcf9834a000e70de3c63f00f38a0123001a13a49c3400420300f6c21200e717e2dc384700e70a02020a4f0005061000010204043e0001000102004618000102000bc29a5f00080de3e431004b0ecdae35002000000a13a4a433003800002e0114abca02015673000738110016141500010000080c0000014300010002001802060a74000a0610000c02042e0001021a002c48++unpackRounds 32 312 0x8040514040b02020208a00906f70f00a20691dded1bbcb8f0840256f4ecce3100240000ba1cd3cfae4400a20bdafdbc05caaec309baa3a20dfdcde701aaa28705f000960fb5cdf515848ec8801d00a20f022e0000c5081103310204013101033e0f00a804ece9c80cd8b7a1228392a4c000c001a183934000cc239aa8e201e49dd601dafee3c800a810cce49544008415fca7a91bcae7fc840800b41e1f00b74e1308040514040b0202021002020b0c09020804fe00ba0003880e01660000c00983d1bf1eaeacc28500c003caf8ee4000240000d8228392c244002808a1af9a01aaa2850c89b9d014a1c9f701f000100000b41793bdc91db5fbac8000c4000098058888d2400800cc121f0200cf12020634160e6f02c2160f0202100b020a0506a403d4090198041803dd42f3f2e7019883e68100dc20dbb5f604c3aac58000dc0001ee95acdf24b09bf6750034000100a812d093841ae8a3ab9300d4c0c6fd22a5e8be089890a7b500e004c3aac34000b803ac94a5400700f00f00f1011400f50a02f806020634190466040e0a0729000f00041a3b1600010704ff53bbc2e90caaaef00bb0daf315c98aec01fe010ea8e9f931011ef0ec07e696e46a00240000f619eecfaf4801221ab587b04801020000f6d5a6bc3100fa019ccd93440435b2c0a907b5928661cee2ccb50600f60f00f714160200f6041f00f70401fb18042400f60e1413c706030202410b02030f00fd0e939f8e02fa9ae201f4f2fec600280ae7b3c115c98b8a8400f400002409edb6e140003014fd9cb81db7c6c5800113ab199df1900593a99c01a4f4a601adf9a203a1c9fb09edb6e30af700e304f1b2f54000e703c9d6c90fea859e841100fe0f0a0101341e2f0473140102000d020c07020603be0782000b02340402083f010ee78b90000055012112f484ee450162000120ad13002f17ddbb9422c4eed580002b09fedb871bfe8fec8300e507ebcdda06bba1b20ef5cbbfc000f1079ebca94400f5ea06a9f5a50e9fdad402fa9ae4d200d204d78bf2401001100c012f0701150f004f06022821420483180202024e0477020a2312011f0f00cd040421037b8d0daac6b0540124e78bae08aaa5b672001801e9cd8d4001350019c385d65701630590f1e9480801350beff6ac4f013808d0dcbc40010e06cf80c404da8dc7068bd19ac3130129011f10012e041f005706041c26401801330f13025c0f01350cb693ea490399c6ce0685dbc263014a0210028101014ae016014aa614014af615014a05c1f5ea0cb98ff405d6c1d779d3fb0cf8f5ec06d5a2e303a9b8a301e6cae007989a8c4999c706c0d8a703a6ddaf0a98d78e02d6c6be27f51501200f1401210f010d1a2b280b04300f03360000282104320be2eca600026f01358812023804d3b7a0400137f2160137c4110137b4150137000fd0d8e801e9cd8f000892ada80892ada500000b80bff40b80bff30002e8afcc01d1d2d10793c8bc05dbd5901ef24c01140f0c02110f250115041f01160bad93ee440120000123c41001720383d1940383d1930190011fac11004f04d3b7a204d3b79f82011ac6fa00010685dbc60685dbc3000005ede3b205ede3b1000077ee9677ee950de78be213f11f00fb0f1900fc2c1f4f06eb0adfa93f02f701010a8e1000fde2ece83601a303010db41302f70daac78048b102f70ac68bca4f000a0adfa93102f7010219b21408e50be2ecf047018f0cb694ba48b10dd609cd8af64f00fd0ac68b310fd00102190402f704010db81303f40be2ecf848b101fa09b5f23f0adf01010a0010e90114010c8e1000fddfaa280dd60bad94c049b107e808c6ea9c4f00fd09b5f2f04101fa01010cb81301a303010d961300920adfaaa248b107e807f3d3aa4f000a00010abc1009e201010c030adf09cd8bc04801fa0ac68c9c48b104f107cbf1ae00026f010aca1202f7000219e01408e503010d9a1304f109cd8bc848b201fafff18400025f0216cc1205ee04010c0005ee04010de81301fa09b5f338b20adf06c9f08a4f00fdfff1a43203f403010cf21100fdf3d32805ee08c6eaee49b107e806a7a0ac4f00fdc9f0a83201fafff1c83602f707cbf1fa4703f407f3d3fc48b108e505f5aaec4f00fd00010acc100219cc1800fdfff1d038018e07cbf28048b004f18b05c5e2aa00027f010a8a1202f7000219f01407e803010dd21304f106fff1d848b006eb8b0589effe00027f0216c81200fd0112010cae1100fd03010df813009206c9f0da48b201fadfc0e23f00fd00010a9e1003f404010cee1000fdf5abb63801fa06a7a0fe48a004f10f00fdc4b7d03e01fadfc1823203f401010cc21301a303010df613009205f5abbc489f01fa0f04f104b79f924e001b0104c4b7f05000fddfc1a63600fd0589f0ca4701fa05c5e2fc48a003f40f01faf8d0a400025e010ab21200110110010c9413002f0212010dac1303f40589f0d248b000fd8b03d5d1ca000200019f010ac210020b0113010cd610010d9c1a00fddfc1b4394f00fd040516040d5f000a04152000fd0500fc041500a202102c00fd038b8aba4f000a03d5d1ea000002010091010ce61301a303010dde1300010004c4b8a2574f00fd0706160f065f000a1310000c1a0202174400c30a14006c00181e00fd8e1f003e02f7c1f040010ad814000101010c8e1300fdf8d0ee38009b00003604b79fe4444f00fd020802020a5f0005061000010204043e000100010200461900010f00428c09b0948b02ee818801a0000a02f7c28e0150001c038b8afc44002900000b03d5d2944300400010002503f8d0f60209b0948d09b0948c56e3000738110016141500010000080c000001430001000200061202060a84000a0610000c02042e0001021a002d48++unpackRounds 32 117 0x2000002020204f386b609ae90c50aecd19c03f0001e02042b00200baceabb4100240101a814180182030494002c04f386b506b9e485870d002c04f386b607e0ac878f002c0e00840ff6d1e50d89ac948e09002c041f002c11c383a203ccbeb38705002c021f002c07fd8cea0cebab928b0900b014b0a8f305f9b8848f09002c041f002c10d5e68c0dbfeaad8715002c03f2f7a922a8a2aa8f0200580f002c0af0d7bf29a682c08b0900841f8cd6fb0788f3888f19002c0f9e819d2dd3ac9e8f01002c021f002c12818ac930b6b5ca8b02002c0f00c727fbe3b70ff7ffc48309002c061f005f2daedcbf15aaf8cc83002eb8a68c31003101a81406120182040802a8036004022e81c5ed15fde1faa2003332a59eca1387c2700038090039166c05040850032b0000860411003e1990b3be1482fb8b30bacac6c0004103f8c2b44000455418004714026c060a030206810093319497b105e5cf865896d327e2cd8c00f8004901fae6ed01cfde99800b00490f009b0000ee05004b5896d323ce97dc08d7fdba058db8b105d7a8da05c8a0ce08f700500a005112020468080c050483032d35a8cce109fa84b68b00522e81d49607c6aee209a1ede105a6848804dc93df05f00d0052061f00fe0000a50500520b8bd38d2b9af3ba0aad8fbe0c88cebd0191ced8029f82ac0ffbdd880df81200520f01650100540ce0e5920eafda832ebefab003aab3f101f40058018584c9139fe3fe8400580900591015005a09100500b4079dd1ac08ecc69d28fbe6ca03b0d1840197f18f05ff005a06c898af18e2f7e4840e010d081f05005a07a5dfe927b580968f005a05f2898a01d5928304b5d5ce088efee31aa9de9805f00e0059021f02060b00b505d6eaf80af181db2b80a2880292c2e17d9fdd04f1005a0bdaa0d51df5808a840b005a040208044f012a0110012a07005c01e1b7e006fbcec3278aeef003d9a99504bef9ee05f0005b0fcfd3ed21eab3a284005f541e0060680a0804050c01020095006100006205006305ca839d25d9a3ca85006309e5f8ac01cef4f20880f7c011819f9321f0d8aa01aba69e09f00067361e00681a4e0b0e070610090208000304d6006c060402388fadbd2fecbaa7007029f9b08807cedcad8000709a96e40ca183fe15a1abd124a59df402b4c5c904f103007c361f007f12084e0c08040512020902020206e700840c008300008609ea8fdb1f94eade84002400001400001800009920c6b6a201fac9fc8400ff05caaec540006205cbb2dc40008d38012e008f0a0602064e0f6a0091060093041d007b041000950b94b1e40cb9a68921e4818cc100adf4d8ef3100b92395ccd055d5d478009a07d685cb440076000082089ac98a4001009e011f00a0081b009b4e11043100030810000d000001001400010242f3f2e70683ffe807a8f48d1cd3cf9001e49dd601cda4b20afe00240fb5cdf521e481aa0395e8fc0481e9fa05caaec309baa3a20ce6b7c701aaa2870c89b9d00aa59bf90edcc6ac61cee2cc09b0948d09b0948c562af4000738000001410001001e14061202060a80000606020202040202044e13a0++unpackRounds 4 5 0x20406b1c78c61cee3f201ae010200020402f0001801bec0d640001ca614019a0251001e0291dbf703d09cce86001e02000002020204f386b605a49ec106e2df9861cee2cc0101a814180182030ff8)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
def plan71q12:List Round:=FullCountInput.inputs.zip (unpackRounds 32 317 0x1602021702501501eb0f1804c0061013a4ab5f03dc0ecdb53818f60de48538002a0bc2b73800f7e5d008b2d413a4b08002f60ecdc2380f00e531e5dc3f1804bb0605de2d4f1b0feb57582f1505ac0ecdbb3f189e0de48f3805f10bc2d9380036b1000000328adc0ecdc0aa18e00de49a380d00e30127cef64f1804ba05be2f1a02d60f00f2090b00980a0de4954f08830bc2e13805f10a96d3380b5106003600126c29ede20de49860000f080e00e3010000219eb0167f1609730405a43f1c02d60f05aa070b00980e0bc2e94f00450a96db3804bc050036b31100f2c2190ec221ccbe0bc2ee6000bc080b00e30f02a91bdbba321800f2058e2f1b04ba0f05ab55180a00980e0a96e34f1722b0bb2900e3e31a03ca0300368313166f9a8a0a96e85009880006b0c8470a00e30f0cff16cb80301401200e1f00f2f4101504ba0e1f10ac0e0a00981606b0c14f159705c2eb01005800e3a71802dc0000369d00000015b6f606b0c6a6000fc2f8290a00e3d41f107197ac0a3013002d061f02d6e2104610a105c2f13f0fc70590b13800f2b3c12913370488280c16138fc205c2f6600e000590bc380d00e3010e8e9c4f1900f2bc1f4610930590b53f0dedb3cb2900e388fd290fac03baf9380bebfa0590ba41000fb3d6290d00e3010ad2ee4f180fa2041f1b04b80f0fa1080e00f2b3d12f0eca048985380046020003bb9b5605a6040dbeb9e5210a5eb1dc04b3d4500deb048992380800e30f02a90898d2321800f204882f460f9104898d3f124ebba32900e3891a02c7ed190b020bebde048990600de003bbb0380800e30f02a806aafc32180f8003ee2f1b06800f067f55180a00981203bba94f0eab02ba9138075901edc33803c60100e3d1150ae5a5d403bbae500dd002ba9e380800e30f02a504e7f432180f6b03dc2f1504a50e1f06770e0a00981802ba974f0ccaedcd2900e3f51a057d018de700020006f8c202bab802cd01edd8390c00e2010003d9d80c6f150670040203c84f4700f0edd32f00f0c2ff2900f0018e8900480f0d7eeb02010005bdca01edd6b7000fc38a290d00e002dab63f1900eea21f4700eec3852f00ee018e9338057c7f8f28057c6418082604b4e801c38860000f018e9e380900de0f00ecf5c2201800ec03882f460490018e993f048f7f9928057764e128057744f5280742b78c018e9c5001ef7fa4280900dc0f08d0b096201900e9ee1f4605747f9f2f057464eb280574451805820009ed3c1500cd02e5c87fa25003bf64f6280a00db010073be4f1803a302d42f46057364f12f010545a12800dbc519090700278b3701b68de864f44003be45ae280700db0f02904bfc2118057202ba2f1608ff0f048a57582611057245a72f0a5d3ccd2808fe2718080318832900e9c1aa45ac4009123cda280900db01000033c45f18057002a82f1a02b90f1600e904021a3cd35f097727b92800db0118a3014700cd10db020000018d8e3cd8a7000e27c4280c00da22b40e024f16056b02942f4600e827bf2f00e818af28057c10fd023801180ddb0000005eca27c297000e18ba280a00da010014a24f1900e8ec1f1d039f57582f1400e818b52f002200003187022504be0dff2703a0010008fb00000040ba18b8b6057d001192370a00da01000af04f1900e8d21f15055d0c020502065f01d503039b0e008e0c118d3e056d0e892806aa099f28039c0499280555d211903001ec000e94370a00da010006a04f002e0014047401b82f1e03950f00e455150a008e0c0e8f3f000e09a72800dabd1900010000e4038f0000001f880e929401eb0009b4370800d9c61f009dda1a201300e7101f00e79e101501cb10050202045f00e70a0a008d1409ad3f01cb04c52800d9b3000239002e7d1602d5a809b230000e04d2280c00d901a6083f13002d08020402018c2c7f180001021f01cb031200e404cb2f003400043503bd2402a70100019f0056043a1f17035aca04d03002bc0003c8370a00d501542f1800e2681f1400e20f031805082000eb00002b55150a00890a03c13f01d3a91900d4411802c204002a05b003c64402aa0001b4370900d3011e103f130001020402124e2c147f000d0d00d30600c50a17001200011f57580055460a00870a01af3f00f1491800d2231801a90100202413000efc01b23000c556180600d00f022c0c18201300dd12020402345f00dd0b0600d0081f00434f502700244d100a00840a4f2f015e2b18000f0401460600c82c00000052540073001938170600c40a1f009206101300cd0a020402222c167f000d1c1800c40000250a14013d000037384b0028351306006b04312f008c09002800a408170074343628000f000014360700980c1f120001021a28064f002917021a3600010300791d1e2900161b1100470d1a00220212000a0214000c1002123500010000090c140059121a000109004c1c042a001900001a030428000c0102053500010006020a0000017700010002000e440001021a000f02000102000200002e000200f7++unpackRounds 32 451 0x160202170250000d052008500c032f01d38701883101d385182501430803d5d29d026f00a0851a0b3b0500a0b11207e3011600a0a51003ab00110df90485c3bc4f01f30301a4000d01c403efa38801c6f9978f12c286a0d85396f47cd1a203d5d2a0d00010038b8b90483001b401179a8496146f2e01c1060206020be6477f2e00010f0b4a830184300837811822013112038b8b8b5f01b8f7c2b93901b8ee81c93901b87efc9d01a9e39f78110d7909a6d8d24f0501b8a11f01b8f91901b803c1f7986f88b37bb1a0038b8b8ee00010f7c2c6392d01a20f01adc2102e01ad08020bda445f2101681800153f001a7f01803700d37d172001171802f7c2c15f01a6ee81d13901a6dbc5b3024900ad43e3fd370401a60f10b709cc8ba602c9a74096d9ad1201a002be8fc802f7c2c48f0010ee81de39290190159f89c41a5f2c0001020bca424f21019c120f2f1ba70805020202797a7100cb77171e011a1202ee81d95f0196dbc5bb3908e002008893150178001eb1a9471501960990ade202fa9a9b8f0172ebd6a602c8ce9b01ea819f5396f2049a859c02ec82c707f0018901bac59802ee81dc830010dbc5c8391d01780f016a13ab91362203010f04480bb04037280001021f018b000001051b01810f1bd3dbc5c33005e206007a9b11008b060170bf11018017aeeb380405f10f0fd106a3dfea6f88b17d0180029fc9f032efac02dbc5c6bd041a02a0ada8481d016d0f017011c4e5c04328017c020b963d4f2204690f02f1777800754d1a01011202a0ada35f09a2070077c71005b8030077810024177209e2c73703060b06017006b788cc4f01017c01c9f6e602a0ada68f10b901fafad44823016b0ff1e2b01a5f20017b081f017bfe3c23210444160302094f0a96757626003873111a01011601fafacd5f00a7f3f889390169dd002b170001feaea8470301070a0e0e05b6fcc06f88b323888a01ea81a1ef016f76b88201fafad2760010f3f896392301650ea4f3ec4f12830b1818b0020aea3c4f000100270a560f016c6b161900fb0601f3f88f5f0a4b0300730416ae0210016bd382f9014500738d002a0c069b0f016bdad8ac5396f201ae82d427e1fb12beb123888a268be401f3f8940bf50ef20001e6abf25720014e01000ce9dbe26f23015a04020c040ac83b7f02ac0a140fd40f08e36d6e211d0155021c01e6abeb6f016c0000668517032ccceead390049050146d71202c00d04014d03eb99905396f273d5a801e6abf0ef0eb901d38390481e01460bbf84b80e5f210001020ac4374f02a40a1302970a1f0b5a0706ad001600e60601d3838b5f0066b91b0144971a0652000d5601aad6f1450c370809014703c4ca845396f228cef001d3838eef0238082201400aa3df82145f20014e16020a96375f1803ca18152f014d09014865151416200e01cceebf5f029a0600628111028e02006295150c06000068bfaf5603cd02a9a2c603fc9bc18702013c03c4d9902ce0d801cceec4bf0e5101bb988e481d0135099fe0fc4f200001020e0a86365f14013e1c1f027c0c013a65151200d41a01bb98875f0010aad79d39012ea31b113001deaafc48015c0308680e013401b3e19c01bb988c88062c01aad7aa480d012f0f0130099fe0371108001c04dc0209fa344f14085b1a022f013d0a00676846003565161200d41a01aad7a300007f005ead19012ef31b10f37fd3e33804dc080131b11e013104c9ceaa01aad7a884061a019ba5b84817012b08a08ce64f0847011b013609e02f16013a0202153f0001010ba06768653b1200d01a019ba5b35f0fc60183fdfb48005d04012a851206f92291db38027e08012d021b038304929f8e019ba5b6850eb50183fe88480b01280f010b07ace4da470833001c013409c6343f1404be1a0401134f0ca30501360a1200cd180183fe815f0f8f7fd48d38108273a7f93810826beade01f9faae6f88b301d2f8fbe806012903afe0b00183fe868f000f7fd49a380b01200f010306c198b047002a001c012b09ac343f53012d7fd4933f012d73a88138012d6bcc9738003c00011e27be24025a021a012dfa6490ea7fd4987e000f73a88e380b011e0f011f05d9a6f4461f012d099233024f27012c65662f0128001100c51873a8874f012d6bcc9f380f1f67f1a9380f1f2ecfae018fafcf7809012dfa459daa73a88c7f000f6bccac380b011e0f00cc04f8c69c4620012df8332f1e0001021f037b0714012c04166bcca55f0df267f1b1380eeb60e0c53808e80041e9ca47012b0d024b018af1fc1fbbda6bccaaa80af767f1be381401180104aaffe05f1e01260408de334f1403731802113f07e7040252030125031000bf1a67f1b74f025e020050cd0102340050a91808c4005282a4470a03737c8f8c67f1bc6f06c160e0da380b01190f011a03edd1fe45140caa0f0b8908c82621012863642f003261161000c21660e03f0ab3000053b3170119cf1a0037030119ad130253fc17011cd102a6cb8660e0d88e06a3004dc6be4714011703b2db9c4f08860119012208aa2f15024b0f092d1110049202003563640061461000c0164dc6b94f01943dadd7380117cf1a00660000411af1ea018bb2f874013748878134011701fc8ef64dc6bc7a0680003dade44714011602fcb6d4185f0001001901210890323f18085e0f085b5f602a0236011000bf123daddd4f0245040050d712023a000050b3160381005ba78a470121018bb2fa01a9e3a101a4d1820b9ae23dade203fd065e003af6e4470c010a0f07f6c8add806451301170f040f07f63236170115020d2f01145d5e230325050e00b3183af6dd4f000f36a4bd380048e9002a082365b18437011dc5b0ce01c5b0cd720106019cbd863af6e27304050036a4c8471200ff029eaed40c5f1a07550407e4304f14031e1202020b025f0521005d2a0e00ac1236a4c34f0043f31a00fdef002a051f2894f737021b03010501bcc1a236a4c67402d9080e00fa0f00ac01f699a81452160648040a020207c42f7f140313141f0109041200725d5e00005b550d00a9123488f9005f042229fef73700360200fa9b1400010001060fe0925cca82640106588cd43488fe66000f29ff84380b00fa0f00bd01d393b4421504110a1f005f07aa2f311402de0e0b2f050d06010459150d00a91229fefd005f050a2895a33704ff020040e114031100003f70f8ec018fafd1740103a960eb9c29ff82008402232895b0371100f401b4dc984f140102061f015e07922f3214020414092f012a01020a030101030c00a3122895a94f02042385e93800f2871a002000021bcee700660100a752bbb42895ae73041f2385f6380f00f40101998cfe086f130103081f0305f812150205101f0104020620010c00003059150c00a50e2385ef4f011800003e9116003f021bcf894700230400f4a9000032010174eeb62385f46504151eb79c380f00f4010181aaa0106f1300010f016106da2e1442000d0d00f50600e7100202090202087700315b5c59370c00a40e1eb7974f03171bcf913800f3cb1a0020020124003e9510010532e5cf000066948e1eb79ab202d9011bcf9e470b00f10f00a76cfed4164115012f040c020406c02e168f06000d1c0202174f001e0802020204016500ff0b0c00a20c1bcf974f003d0214003cd31100110100efb91500210200efa3fb0200005195fa1eb0a9289bd21bcf9c02f3000f17e2e0380b00ec0f00a459daa4044113002f0c020402020406a62e9f4700f917e2d93f00f914abc138004d0100ea9d1500210000ea8b022600f91b99f617e2de61000f14abce380b00ea0f00974b8ce4301900f906922d3f190001021f004e595a00000057640b009d1214abc74f003d02140039a511003e02110039ad140001000039e3e300000032e5d0119bb214abcce5000100000c13a4b234000100000c0ecdc2000001640001000de49a000000003da8ca0ac412000102060204020605f82d9f++unpackRounds 32 421 0x2000000025000289eb6a005cad8e27800770d002804c3aac503a8a39387010027021f00840300272cc2ce0c91b296740028081c018c04028be2d0089890a792002abebbca31002d44ffd63200310e9c0404060102008006e401003602fa9ae20280c6e50e82e1da3bd9f000f0003d8015003f140e8805060203068300dc0500430400080cbab1aa01c8b0b08000348ab6a430004507004612060e82070c057502270202300986c8b94edcb374004a0f9ad0861e9aaf79d3fb4edcb3d000500b0051060e8208060405088801e20600520197eeab0ceaebde0291c9f803a9b8a301e6cae005c2eb03ead5800cf80d00520f021e0201980400af01e187f402ee92cd0ec1908002a4f98501f1005701dbe78d05c0f9a283005707005810170059090402084117e80111014007005b02d3ed9b4000e20a8c9af001e187f62ef494b0005c90dc9d09f5eeb274005f3fb9f3e04b00630e820a0e07060a038510f906002000680bb6ace10392e5e987006909cda2a202d3ed998000684999c703bcef8206cfd4eb09bb82c200f0020073d41f00761a0de80b080405100402a908c5040a8f07007f0285db90069bcdd45de7b405a2e1f203faee9504f6008c0796b8ce01c6e2c283007d2fa3a779e4be6001008a0f008d121c00900e0e0706120b60029408037f0ee881af1eeee45bb3c308fcdca85de7b46baefc05fd001acfaac909f7c7a26baefe018d8ada6e9bf502f5008c0390b1fb440800960f0097041e0098111102db08022113d20702f00e009a01cfe68a5bb3c307cbe582b000b16baefc3000be08c6cffc6baefe7700a00696d034007ed299f803daf392740300a10f00a20a1e00a3121401620c15025101157c000256081e00ab01c7da8a05a8d7b48300aa03cdb5984000230001a20887d7ae4300aa01bed6c002a4c9f303ee99ae029cf6fd01f0009d0193a1aa06bcf9ae830800b43ab0838c4f00bb0701db040de8134203b41202000d450bd50002a60509ff04041098f8d553a7c335d8b507a689f401cfe68c05fe00c8000025038d9ee30a8589ee028ededa35d6c603d5c1993cc4e005ebcbee06fbb8910ff300de06fb9fc23cc4e01eeee463d8e8d60d00d90f0600dd0c02060dd4176f01dc180400134500c40303010705d00e00df0100e735d8b505cf9fdc7400e801918bfb40036f08ae9fd64700e735d6c605acabb1700103029dd0a805f7dcee3cc4e0018feca300fe00e26a91953300bd001100f50f0a00f8061f0cb90dd21b0442065d0603043e15d3040a064a081f010383c2d4019ce0d906b6a880b1011803f5c6df40012795a7fa03e5c8f2058ff2f1b707012d8404eedcf45f01034282853300d80183af9b480104b1c3863416010e35d0c1d44f0115041e01140dd21e36025a04160001020d6e0d9202101231010d074d04062f01237980d604a0c6d074012343a89e3000260382a6f906f29aac8301240002db0401436cc5c909bfd798188ba574b2c502b9f7a002d7e3b506fe011703a6bce9480283b6c8860495b3be53a7c371de84d41c01370f02a0ae100c013c06060dc2225f02aa04182e0c76000617001a12014b080411efe2ed6f036d1798a305b0dfca0183c2d6b0014b0000260492bff30882b3a603a6d0a4c3014b00002e07b3bfb747002e01fcdec3098eadec830198a0ffc405bc9e99750304b198be059dde8774011226af8c33014b00016b05bda534011843a8a035cee46321015f011f1001640f005a0a0db62708520b06ab161f0d880b10120007080030180dae0e1488a2a15f01771798a30398a09670017801b3f8ff40002600109705e9f3f24301780000230001960b09a708b7b0de4801c400037f0b019695d8d804f0c7fe04e3dc91be019801f9e48843013c9a26af8a188ba502cb9cdd0188fffa039bf8b604f627018f318c89b04f0c01990f01900db42c0e480b0353160202114f01a5000b2103606b151a09e0041f011315d6d6970186a0d801d9b7c904dabfbc039c828a05f001a000002701e5b5cd07ac939805bf8fd8c301a000002d04e5d6e5480cbe06019f00002d070701c1a602d3b9b27bf4a08f05c2c2ea28037e2ce7e76f88b36801a200001504a9a698199e8643a8a0a3038e0001a658c4f41ccf8d632a0592011f01b114131801b004020a064f01b4331000640a100005000f0a490e000b3f1115031124132e0e32e5d032e5cf02b8f4d4bf01d20486b19f4001e0b19aaa06ba88c607c69fc7b80501e6840599da8e5f0808ae0f01e605e6f1d4528fd97701e90803fd04bdbad24b08818cdf8331002308968cfa02c2ea73015c0001e10601c41bfda73001c505c2e7ae433101da2cd4e9c84f1001e60f11e80d9a363e2504080f065f031900010f016f021e01fdc932e5d25cca8071020b0002f4e7800496faf89106021301ae82d406dbc9c88f04730d091503c3e48605b4e39e8e0476080d021405c8f38a4f024500041704c2c0c0440214a616021406d7fda64e03ee668edf4dea9d6006870001cebbc6cc3039020b011f2c02120602080206020d803f040516cf22045614062f0f6f0f02020c09020871330cc70f022aed110b6804d78acd0598fc9e810206fa01dcc8f205d9c8a28f11094805c0de9a47d5b47f040703f406afe6cc5f020500023303f288f24604b4a81a0232d919023206fdf1d204c2c0be02cff5b5cb042502064501f0889e02e997978002270380a19802939ec58301d206d180944044022d28dc98d04f3202380d80460706160f068f000a1310000c1a14000c0416140b2c0e05020401026f2c04a40f01a108000005c5e2f57e0244c11400fa2c8a92350f093cf4ab9c47d5b46f04cf070e025005b4a8984f04cfa619093f050b5108c090f84e0282000472030e025209bfcbae02e6a9d1199e866d82d2ef020201f2cb886f88b301d2b7de000105c5e38202f4410246a01f00ab2586c6b0061202732f024e081f021704020ce64e040d71000a0410003f041a23048f071906d20f0afd070823015ea9152800010f01ad001e00efcb130251a31805aa04c4b7f1470406f18405f2d3da01fea8bf9f025402c197944706f0f21a024f08049906a7d1c44e06edd71806ed07025008e0b1cc4096d7199e8602818ba203e1a2bf03fe06be01024f029aad844e01f00487e6e640024c929edb0195916002480589f0d64248023f8e1f02470a13000a003602410402060cda536f0653053001f20805023f08ac010141a5170001003307ff101f06b204dfc1ab4500ec0204c4b89356034e03024ae689b732049c8187f473a3a84096d999024b06a5d0cc03a194a88e021e00024a99120a024a07cd84804f18024ab4cff23f021c02d783f44401eb30abe25396f24096d9199e8601bd818001f7002f04dfc1b84546022b21fbbba2065f000c02042e2c06630cce553f000c041c262d02291001020502046f0125a301a401a157330189141f0010c4b89b380227d51b010700064ea7bac7350466b01b046603022606c8cfa401f9fab08e046a090702270897cb924f002e0204650e022603c898bc01ffa1ab8e02252396a7300410079cf03300400104c4b8a85642021e1f83f8de4f00450932042e0cbe53144f20000d1c022f01f51a020202150216138704290204a49b019c36011599122f0174100604c4b8a16f00010300c5dd140212e51b00ee0000b404a0e934002c00043c0805021403f8dff44f002f00043d0a060214018e94fa6f88b17f043304b889a474a59f7a021203e4efd26f88b11798a50198cbe004c4b8a603fd0374000004b79fea663e02060f020f06113b000102120c9c52166f20000d1c0202174f002716150212111000180612000c95019630020893152c016a1404b79fe3000001029f00b9ef1701f50103d5d28b006700b98ad90239022801c5b0cd00500b01fc029eadf45396f47f022902ec82c727e1fb700a01fa04f588cc5396f403c3e48427e1fb4096d901ffa1ad06ff0201f40399e4e604b79fe88f0010f8d0fa393801eb1c95f7820e5f2f004f041f000c0c984e352e0001020a000702060003029f0056018d018e40006d8b1529015a0e03f8d0f55f00d80000af97170010011400af8afb0231009f011500af8d025195fa018bb2f801a9e3a101a4d18202f0002300002da9a2c603fc9bc1018fafd10001c5b0ce03f387a627e1f9029fc9f001f9faae02c9a74096d916f0002502c8ce9b470024049a859c03b48aea01a9b78009ea8402fa9a9b6f88b302ebd6a604cbd401ea81a15396f202d4f4f403f8d0f800000020f3000d03d5d2a2450010038b8b90480010f7c2c6390010ee81de014900010002dbc5c65600010019bab1bc14632c000102082f0001020c804b43++unpackRounds 32 12 0x206b1c75021ff000d00022f000d0406b1c78c61cee3f20ec8010200020205a1cbcc018ffbc009f800180200020448001a02c1c6e640001d44ffd6de1a0eae0206000004020203f080a603f000250700261a120e9c030261002739fbcd02fbc2b47b09002801e49dd6038991fb8f010028040000004f0001028be2d003ac94a50287a08005cad8e21ccf8d94000144ffd6e01406120e9c0411f0++unpackRounds 4 2 0x206b1c7500f000d000206b1c78c61cee3f20ec801df)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q12 : Segment.Describes 6 13 1330644130 1417710524 9 (result 6 13 plan6q12).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q12 : Segment.Describes 71 13 1330644130 1417710524 9 (result 71 13 plan71q12).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value12 : ones 6697414 (unionWord (result 6 13 plan6q12).2 (result 71 13 plan71q12).2)=6663529 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual12 : ((range 6697414).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+12))+87))).card=6663529 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=12) (j:=6) (k:=71) (r:=87) (len:=6697414)
      (by decide) (by decide) good6q12 good71q12 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value12
end PrimeFourthUniversal.Cross.Split87
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H3 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.main (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.main PrimeFourthUniversal.Cross.Split87.actual0 PrimeFourthUniversal.Cross.Split87.actual1 PrimeFourthUniversal.Cross.Split87.actual2) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H2_R1.main PrimeFourthUniversal.Cross.Split87.actual3 PrimeFourthUniversal.Cross.Split87.actual4 PrimeFourthUniversal.Cross.Split87.actual5) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.main PrimeFourthUniversal.Cross.Split87.actual6 PrimeFourthUniversal.Cross.Split87.actual7 PrimeFourthUniversal.Cross.Split87.actual8) (OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.main PrimeFourthUniversal.Cross.Split87.actual9 PrimeFourthUniversal.Cross.Split87.actual10 PrimeFourthUniversal.Cross.Split87.actual11 PrimeFourthUniversal.Cross.Split87.actual12)
