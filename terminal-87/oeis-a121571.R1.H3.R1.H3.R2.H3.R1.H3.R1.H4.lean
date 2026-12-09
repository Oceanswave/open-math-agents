import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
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

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, s => (s % 128, s >>> 8)
  | n+1, s =>
    if s % 256 < 128 then (s % 128,s >>> 8) else
      let v := readVar n (s >>> 8)
      (s % 128 + 128*v.1,v.2)

private def deltaField (format s old : ℕ) : ℕ × ℕ :=
  let code := format % 256
  let v := if code < 64 then (s % (2^code),s >>> code)
    else if code = 64 then readVar 5 s
    else if s%2 = 0 then (format / 256,s >>> 1)
    else let w := code-65; ((s >>> 1) % (2^w),s >>> (w+1))
  (if v.1%2=0 then old+v.1/2 else old-(v.1/2+1),v.2)

private def unpackFrom (a b c d e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Note
  | 0,_,_,_,_,_,_ => []
  | n+1,s,x,lo,len,l,r =>
    let X := deltaField a s x
    let A := deltaField b X.2 lo
    let B := deltaField c A.2 len
    let I := deltaField d B.2 l
    let J := deltaField e I.2 r
    ((X.1,(A.1,B.1)),I.1,J.1) :: unpackFrom a b c d e n J.2 X.1 A.1 B.1 I.1 J.1

def unpackNotes (n a b c d e s : ℕ) : List Note := unpackFrom a b c d e n s 0 0 0 0 0

end PrimeFourthUniversal.Cross.Net.Local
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
private def o6q9x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q9x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q9x2 : List Note := unpackNotes 26 582 69 70 582 70 0x90431228205040a0817b02fa28c28205040a08bc1028235dc3c800051800000000c18280084ba8281
private def o6q9x3 : List Note := unpackNotes 36 582 70 71 583 582 0x48109ac0824083340400801002004008e7393a44826f00000050c000000544590201818050c080200802008020080200802ca2ea08281
private def o6q9x4 : List Note := unpackNotes 42 582 71 72 584 582 0x1202131808240434d01035402358f57e22413580c240a0cd000000039148904de0000c000a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q9x5 : List Note := unpackNotes 44 582 72 73 584 582 0x21da749d4d248240f834d00d506a23b889048270140cd00001800039124a44824178000180140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q9x6 : List Note := unpackNotes 44 582 72 74 579 582 0x7441d4d248240f834d00a06a835006e2241209c02819a000000c003910a5224120bc000006000000325546408020180600200802008020080200802e14175040281
private def o6q9x7 : List Note := unpackNotes 44 582 72 75 579 581 0x440eea69024006d40354003d7101206802819a0030000000145292412003000000140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q9x8 : List Note := unpackNotes 44 582 72 76 579 582 0x1d2a69241207c1a6806a83507eb88904827002819a0018000000e46d2522412001978000002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q9x9 : List Note := unpackNotes 44 582 72 76 579 582 0x3a0c1a9a490481f069a01aa0d4642e2241209c00a06680060000003923e94890482f0000018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q9x10 : List Note := unpackNotes 44 582 72 77 579 582 0x261a85cb53492098c09069a01aa0d4435711209ac0900140cd0000000c00392504a44826f0000001800140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q9x11 : List Note := unpackNotes 44 582 72 77 579 581 0x443f9a9a409001b500d5008f971012068066800000003814a49000c480000000503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q9x12 : List Note := unpackNotes 44 582 72 78 579 581 0x11117b534812000031b5000a06a8036f5c40006240d000a0668000000021f25248240000000140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q9x13 : List Note := unpackNotes 44 582 72 78 579 582 0x986a3606a6924131812000c69a00140d506a42d5c44800313581200140cd000000039309a522400189bc00000002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q9x14 : List Note := unpackNotes 44 582 72 79 579 582 0x261a883cd4d248263024000c69a000a06a8351805711209ac0900cd0000000392761291209bc00000300000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q9x15 : List Note := unpackNotes 44 582 72 79 579 582 0x3a2f93534920903e0d3403541a938cb88904827000503340000018000393c8d29120905e00000180005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q9x16 : List Note := unpackNotes 44 582 72 79 579 582 0x261a936ed4d2482630241a6800281aa0003353c45711209ac09000503340000018000394535291209bc000000180005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q9x17 : List Note := unpackNotes 44 582 72 80 579 581 0x111e04d4d204800da806a8044ed71012068066800000003264949200031200000000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q9x18 : List Note := unpackNotes 44 582 72 80 579 581 0x112258d4d2048000031b5000281aa019205c4000189034000a066800000003f8e94920900000000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q9x19 : List Note := unpackNotes 44 582 72 80 579 581 0x113222d4d2000189001b5000281aa01fb55c40481a0005033400000000018470a94920900000000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q9x20 : List Note := unpackNotes 44 582 72 81 579 582 0x3a3f4ed4d2482400018f834d000140d506a46e6b889048000327000140cd00000003930bb4a448240001978000000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q9x21 : List Note := unpackNotes 44 582 72 81 579 582 0x261a91b2353492098c090000c69a000281aa0d4c2a5711209ac0900cd0000000393b624a44826f000000018000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q9x22 : List Note := unpackNotes 44 582 72 82 579 582 0xe8c269a9a490481f069a01aa0d476a0b889048270000a066800000003000e49d0a94890482f000000180000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q9x23 : List Note := unpackNotes 44 582 72 82 579 581 0x111da0b5348120036a01aa0139cd7101206806680000000376725248240000c00000000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q9x24 : List Note := unpackNotes 44 582 72 82 579 582 0xe93991a9a490481f069a01aa0d4dd78b889048270000a066800018000000e50480948904800019780000000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q9x25 : List Note := unpackNotes 44 582 72 82 579 581 0x44dd5ad4d204800da806a80822e5c404800018d0000a066800000004670a5248240000c00000000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q9x26 : List Note := unpackNotes 44 582 72 82 579 582 0x261aa087da9a4904c604800031a68000503541aa333d711209ac0900cd000000039520a25224000189bc000000002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q9x27 : List Note := unpackNotes 44 582 72 83 579 582 0x3a46603534920903e0d3403541a94804b8890482700cd0000000392c2c929120905e00000018000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q9x28 : List Note := unpackNotes 44 582 72 83 579 581 0x44a3f36a690240000031b500005035402c2817101206806680000000330692924120000300000000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q9x29 : List Note := unpackNotes 44 582 72 83 579 582 0x261a96122d4d2482630241a6806a83533021711209ac0900cd000000039516ad29120000626f000000000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q9x30 : List Note := unpackNotes 44 582 72 83 579 582 0x261a997f2d4d2482630241a6806a83551665711209ac0900cd0000000395c2b9291209bc0000003000000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q9x31 : List Note := unpackNotes 44 582 72 84 579 582 0x261a9458a6a69241318120d3403541a9709c5c44826b0240000a0668000003000003937208948904de0000000c000000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q9x32 : List Note := unpackNotes 44 582 72 84 579 581 0x112e11ad4d204800da806a806e3c971012068066800000003a6ae94920000312000000000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q9x33 : List Note := unpackNotes 44 582 72 84 579 581 0x11371c6d4d20480000031b50000281aa01d3455c400001890340000a066800000004d21c949209000000000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q9x34 : List Note := unpackNotes 44 582 72 84 579 582 0x986a74cd9a9a4904c60480000c69a0000503541aa68fd5c4480000c4d6048000140cd000000039515ba94890000189bc000000000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q9x35 : List Note := unpackNotes 44 582 72 84 579 582 0xea68ee6a69241207c0000634d0000281aa0d54565ae2241209c03340000000e57c5325224120bc0000001800002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q9x36 : List Note := unpackNotes 44 582 72 85 579 582 0x261a9455e353492098c09069a01aa0d4be251711209ac090000140cd00000001800039373c54a44826f00000000180000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q9x37 : List Note := unpackNotes 44 582 72 85 579 582 0x3a5f10ad4d248240f834d0000140d506a6e764b889048270000140cd000000000c00393cdc54a44824178000000180000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q9x38 : List Note := unpackNotes 44 582 72 85 579 581 0x44dce91a9a409001b500d500f36cd7101206806680000000461714a490480000300000000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q9x39 : List Note := unpackNotes 44 582 72 85 579 582 0x261a9e6d2353492098c09069a01aa0d51857d711209ac0900cd0000000395054e4a4480000626f000000000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q9x40 : List Note := unpackNotes 44 582 72 85 579 582 0x3a8c2a0d4d248240f834d00d506aa0a78b8890482700cd00000003953fb84a44824178000000180000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q9x41 : List Note := unpackNotes 44 582 72 85 579 582 0x3aa0a5ad4d248240f834d00d506aa7f4cb889048270000140cd000000000c0039682364a4482417800000c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q9x42 : List Note := unpackNotes 44 582 72 85 579 582 0x261aa9fcbb53492098c09069a0000281aa0d5a088d711209ac090000140cd000000000c00396c91b4a44826f00000000180000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q9x43 : List Note := unpackNotes 44 582 72 86 579 582 0x3a682156a6924000018903e0d340000281aa0d4d9210b8890482700000a0668000000003000e4ebb5094890482f00000001800000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q9x44 : List Note := unpackNotes 44 582 72 86 579 582 0xe9b23e9a9a49000006240f834d00000a06a8353aecaae2241209c00002819a000000000c00393d5b425224120bc000006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q9x45 : List Note := unpackNotes 44 582 72 86 579 582 0x4c353aec3353492098c09069a0000140d506a7ab555c44826b02400002819a000000000c00394d8cb252241378000000006000002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q9x46 : List Note := unpackNotes 44 582 72 86 579 581 0x113d5a3b5348120036a01aa026c611710120680668000000060c11a524800003120000000000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q9x47 : List Note := unpackNotes 44 582 72 86 579 581 0x114d8bab53481200000031b500000a06a80c18115c4000006240d00000a0668000000067e2a2524824000000000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q9x48 : List Note := unpackNotes 44 582 72 86 579 581 0x1160c01353480000189001b500000a06a80cfc425c40481a0000140cd00000000000186b9862524824000000000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q9x49 : List Note := unpackNotes 44 582 72 87 579 582 0x261a99f868d4d24800001898c09069a00000a06a83535cbe9711200000626b0240000140cd00000003939a7f5291200000626f0000000000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q9x50 : List Note := unpackNotes 44 582 72 87 579 582 0x261a9ae5d6d4d24826302400000c69a00000a06a83539a7ad711209ac0900cd0000000393fd40d291209bc0000000300000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q9x51 : List Note := unpackNotes 44 582 72 87 579 582 0x3a734ee3534920903e0d3403541a9fe9e2b8890482700000503340000000180003941fde929120905e00000001800000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q9x52 : List Note := unpackNotes 44 582 72 87 579 582 0xe9fe9c4d4d248240f834d00000503541aa0feceb889048270000050334000000000c00394da54d29120905e0000030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q9x53 : List Note := unpackNotes 44 582 72 87 579 582 0x260000066a83facb53492098c09069a00000a06a8354da501711209ac090000050334000000000c003955572d291209bc000000001800000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q9x54 : List Note := unpackNotes 44 582 72 87 579 582 0x3a9b499353492000006240f834d00000503541aaaab70b889048270000050334000000000c00395d97f529120905e0000000180000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q9x55 : List Note := unpackNotes 44 582 72 87 579 582 0x986aaaad4b53492098c09069a00000a06a8355d97a9711209ac09000005033400000001800039666e65291209bc0000000018000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q9x56 : List Note := unpackNotes 44 582 72 87 579 581 0x45765dc6a69024006d403540666e1d71012068066800000006982fd292400000c48000000000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q9x57 : List Note := unpackNotes 44 582 72 87 579 582 0x3accdbc3534920903e0d3403541ab4c15ab8890482700cd000000039732bbd291209000001978000000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q9x58 : List Note := unpackNotes 45 582 90 90 584 582 0x13026b658141d960506cdb69dee91a39605315d241318120d34000000d506a1ccadd40000711209ac090000003340000000e43cfc0280000522413780000000006000000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q9x59 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9ad3c9d1c72c0a62ba0480000000c6d40000028000006a801e7def40000710120680000019a000000003ebd408000052480000031200000000000a000001800000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q9x60 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366b4ef0e4bcb0298ae812000000031b5000000a000001aa007d7a3900001c40000006240d000000a0000019a00000000481694800005248240000000000140000030000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q9x61 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366b4ed4d0dcb0298ae800000189001b5000000a000001aa00902ce100001c40481a0000014000003340000000000006056e2b4800005248240000000000140000030000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q9x62 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366b4e3f3b9cb0298ae8120036a000001400000354000000c0adc52100001c40481a000001400000334000000000000605b80ca800005248240000000000140000030000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q9x63 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b69aa4f339605315d24000001898c09069a0000014000003541a8b7014d00001c4480000031358120000014000003340000000e45de13280000522400000189bc0000000000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q9x64 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366b4d08983cb0298ae800000189001b5000000a000001aa00bbc21d00001c40000006240d000000a0000019a0000000062c57c8000052480000031200000000000a000001800000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q9x65 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ccb028366da67148de5814c574904c60480000031a68000005000000d506a3162ac40000711209ac090000003340000000e475690e80000522400000189bc0000000000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q9x66 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9b699289a79605315d241207c1a68000001aa0d47568ea80000e2241209c000000cd0000000391f8a19a000014890482f0000000018000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q9x67 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9b696d42839605315d241207c1a68000001aa0d47e284280000e2241209c0000028000006680000000003000e48dcfd6800005224120bc00000000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q9x68 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9ad2b787a72c0a62ba04800da8000001aa011b9f6500001c40481a000001400000334000000c0000000911c1480000524824000000c0000000000a0000018000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q9x69 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366da4f1d3ce5814c57490481f069a0000006a8352446fc20000388904827000000a0000019a00000060000003925f829a00001489048000001978000000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q9x70 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b6935dc779605315d241318120d34000000d506a4bf04140000711209ac090000003340000000e4a2784280000522413780000000006000000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q9x71 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366da4a14d4e5814c57490481f069a0000006a835289e07a0000388904827000000a0000019a0000000000c00392c5c5ba000014890482f0000000018000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q9x72 : List Note := unpackNotes 45 582 90 90 579 582 0x2604a58141d960506cdb489920dcb0298ae92098c09069a0000014000003541a962e29100001c44826b0240000028000006680000000060000e4bd55ae80000522413780000000006000000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q9x73 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366b47a98e1cb0298ae8120036a0000006a805eaac540000710120680000019a00000000c9d0708000052480000031200000000000a00000180000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q9x74 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b68dd69439605315d241318120d34000000d506a64e82640000711209ac090000003340000000e4d2784c80000522400000189bc0000000000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q9x75 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9b68c473bf9605315d241207c1a68000001aa0d4d2782880000e2241209c000000cd00000003937fe322000014890482f0000000018000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q9x76 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366da2cc901e5814c574904c604834d0000003541a9bff14900001c44826b0240000028000006680000000060000e4f2f8f280000522413780000000006000000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q9x77 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdb44c1187cb0298ae920903e0d340000028000006a8353cbe3320000388904827000000a0000019a0000000000c00393f3a7ba000014890482f0000000018000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q9x78 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366b439115dcb0298ae8120036a0000006a807e74e540000710120680000019a0000000111b56080000524824000000c0000000000a000001800000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q9x79 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366da179030e5814c57490481f069a0000006a835446d4f20000388904827000000a0000019a0000006000000394b5e65200001489048000001978000000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q9x80 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b6834a9df9605315d241318120d34000000d506a96bcb840000711209ac090000003340000000e53345b880000522413780000000006000000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q9x81 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366da00b7a265814c57490481f069a0000006a8354cd16520000388904827000000a0000019a0000000000c0039546183a000014890482f0000000018000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q9x82 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366b4073b68cb0298ae8120036a0000006a80a8c2f540000710120680000019a0000000157d51480000524824000000c0000000000a000001800000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q9x83 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b684af77d9605315d241318120d34000000d506aabea7840000711209ac090000003340000000e56b4a3280000522400000189bc0000000000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q9x84 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9b685795899605315d241207c1a68000001aa0d56b4a0e80000e2241209c000000cd0000000395e2d9a2000014890482f0000000018000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q9x85 : List Note := unpackNotes 45 582 90 90 579 582 0x2604a58141d960506cdb43f3fe2cb0298ae92098c09069a0000006a8355e2d9120000388904d6048000005000000cd000000000c0c1d1290307449c072c6c51640000291209bc0000000003000000140000030002536e7a094db9d8055aaa37a8000032041df7148183bee2b00000014000003020080260b6e1404c16dc18080200976e361012edc6be0200b738bc1000001750400000281
private def o6q9x86 : List Note := unpackNotes 44 582 90 91 580 581 0x258141d960506cd684cac18cb0298ae8120036a0000006a806362822000038809034000000cd0000129b73d02536e76006aa8dca00001492000000624000060b6e140c16dbf80000060002edc6c205db8d7c02509eed24000019041a34a8c08e4e43c811a0584b000000c1074cd1b02012092d49024125a8e0402012c03fe5025807fc60c000000c4b82fa9100000175
private def o6q9x87 : List Note := unpackNotes 43 582 90 91 580 581 0x258141d960506cd68617fdccb0298ae812000000018da80000028000006a806aa8d3a00003880000006240d182db89000000cd0c16dc180005db8d840bb71af80213dd9c800005248b07aea890d02c278074cd1b002092d4904125a860000018001601ff282c03fe3000000061304b5b40000190434d757c09462b8e8114871cf000000c116b41af02079a7ee04cf1d75408d55163810d4b847020e69582064e60d0c8908124cc7810c3e7ed00000175
private def o6q9x88 : List Note := unpackNotes 38 582 90 91 580 582 0x3c960507658141b36d0fd32459605315d241207c000000c69a000000a000001aa0d4dce2d74000071120900000019390a92b8800000668681613c03a668d8010496a482092d4701ca5d029080000520e60d0c890124cc7958d02c2780d35d5f0518ae3a0521c73c00000305ad06bc01e69fb833c75d50355458e0352e11c466af5bcc8000032483a09d718c0000033410d35d5f019450b8ea24116b41af0103cd3f701934f0112341058c3a900000175
private def o6q9x89 : List Note := unpackNotes 33 583 90 92 580 582 0x26048960507658141b1b68c9291365814c53a48824b51c26302400000061a6800000140000032a0d4d8c2a520000388913fad8784d60734ac1090d3c0468000006341a0584f00d35d5f028c571d05eebb2908a26eab003cd3f72d46eea9480000520c329ea9612039a5608d8681613c743eb9b6a0219da165171dd65bd8000006034d757c54518ae3a17239e78ae1201e69fb84ca9bad9a800002a54190bd1ac50d041a6babe03a25717d2000002c5
private def o6q9x90 : List Note := unpackNotes 30 583 90 27 581 582 0x3c4b0283a58141b1b6908849e4b0298a749159d9c10900f34fd8f82f46b1069a07a72fc00000195034d7579a9d24fbf00000e2073cf15848079a7ec8c34f01180000031a0a4d49c0276b6c603eb9b6814fa71c03ade34500d35d5e3a82db670000014810726b490904079a7ec042935270040a4e898040adf288041a193e400000316276b6c61a1f5cdb40e138b2ee12069aeaf1159c85c800000ce9
private def o6q9x91 : List Note := unpackNotes 30 583 93 28 583 581 0x4f7a50776fc33b14ca50079a7ec062a5dc04b0283635a24c202012c0a629d039e78ac2401e69fb00d3c0440da82a8d3e4000000654069aeaf0416db14000003880726b49090079a7ec683e62d9800000063406864fb013b5b6300fae6da1a29f4e380e33ba7af0069aeaf048c0e1a00000148204ca0290908079a7ec081a193ec080a4e898089035533e000000189084ed6d8c083eb9b680809c9a54242069aeaf021e6d46c000000ce9
private def o6q9x92 : List Note := unpackNotes 25 583 64 28 580 70 0xea68c93d5873b8b312a61462b8e001202601e609b0948d1b69427615026c25388e923a5565f001318518ae38004824355140069a0aa34f9012a283eb9b6801c95bff6f8e018cc08df4004c61462b8e001206b0a23011a281a193ec00280a4e89800c89502610007c9ad08d58009141f5cdb400364b6b6198506a43771a48004a441820940468052744c0048486aa2800d03eb9b68000411f710669
private def o6q9x93 : List Note := unpackNotes 22 583 64 28 581 582 0x1d4abf020b0e771662503eb9b680078098079826c252346da509d85409b094e23a1ad08d5800903eb9b6800d824355140069a072bc6e012a0149d1300292925c851c071726f64800903eb9b6800981ac288c046b2108579a002602a9107002a1825cd0001e28864f700120149d13000d16d6c330a0d062083a000029410149d13000101b7d170669
private def o6q9x94 : List Note := unpackNotes 19 584 93 28 581 581 0x12957e041c33b14c9281f5cdb401366990258141b0d6925295c84b0298a3a1726f648240fae6da006b0a2506c4050832600000031500a4e89889667afb000000e258afc4ea412d07d736d0101c876c0000000c342036bf630202a9107021825cd00e2133215048052744c2260f53b0000003d9d
private def o6q9x95 : List Note := unpackNotes 19 584 93 28 579 70 0x7510c671b86762992514052744c1e09b34c812c0a0d86da494a57212c0a628e8a2133215048a0293a261b0358512834d07e9b270000000c5450154883889320fce000000e207b59bd4120149d13001c876c0000000c34176bebc00b29745012e91a201bf66e7048055220e046bfa48000003d9d
private def o6q9x96 : List Note := unpackNotes 19 584 93 28 579 69 0x12886338dc33b14c9294052744c14181ffd0258141b0d691bb69484b0298a3a50f6b37a824a0293a260a0390ed606c4066a464000000315280aa441c293b8296000000e2052537e4120149d130032ba3f0000000c3408074fa00b29745012e91a201999bc7048055220e04206408000003d9d
private def o6q9x97 : List Note := unpackNotes 17 584 64 28 580 69 0x2510c671ac39dc5984a50149d13000a16518e409b0948d0d68f2b055826c2538874a1494df90009280a4e898005032ba3e0006c413a58de022a50154883800b28ea7600701a0149d13001202ad5ac02220594ba280012e91a20001eb05960012015488380016c19081e9d
private def o6q9x98 : List Note := unpackNotes 15 584 64 28 580 70 0x3a832685f61cee2cc2514055220e003c2ca31c81361291a1b28f2b055826c2538874507ac16580048a02a9107002e065747c000d2407d49f8022a282ca5d1400891d4ec00e03402a910700240fa93f0045520721dac001a0594ba28001184dda1e9d
private def o6q9x99 : List Note := unpackNotes 12 584 64 28 580 70 0x1d419342fb0e7716612a612e91a2001200bf63a09b0948d0d94afb28b8136129c43a18aa157440024509748d1000f079d71680068a03ea4fc01153414d16c8000c706158e035a09a4594024a9065b6941ea1
private def o6q9x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1d7aa622161cee2cc25285345b2001e017ec741361291a1bd57d945c09b094e21d191027c980049429a2d900070f3ae2d000d489cbe16008a80cee9c80031c1856380d482ad3201cc5
private def o6q9x101 : List Note := unpackNotes 10 584 93 27 580 69 0x12f54c443867629925285345b2050385be012c0a0d86c5544bad84b0298a3a31f3e9ed049429a2d9003b2a4a83411f79dc000000315019dd390968dd6ec00000a9d1
private def o6q9x102 : List Note := unpackNotes 10 584 93 27 579 68 0x4bd53110e19d8a6495429a2d9050b5b57812c0a0d86ea69ea8f09605314742ed20aa0905345b20044a16106807d3f7400000062a033ba72068dd6ec00000a9d1
private def o6q9x103 : List Note := unpackNotes 10 584 93 27 579 69 0x75cde44bf0cec5324a5033ba721e16b6af0258141b0daa69ea8f09605314742077ec609019dd390044a1610682f2122800000062a035490305a8350800000a9d1
private def o6q9x104 : List Note := unpackNotes 10 584 93 27 579 68 0x4b9bc897e19d8a649540cee9c850e768ac12c0a0d86ea5110f509605314741a4185e09019dd39006c2884068097e23c00000062a035490305a8350800000a9d1
private def o6q9x105 : List Note := unpackNotes 9 584 64 27 580 68 0x4b9bc897b0e7716612a819dd390014660ca4826c25234374fc5601026c253887404284920012033ba720024354cf8809080d5240c002d41a8454d1
private def o6q9x106 : List Note := unpackNotes 9 584 64 27 579 69 0xcb6746dcb0e7716612940d5240c00b198329209b0948d0d89f8ac0204d84a710e811f04b0002406a9206000a5a3df009086089cf40026b170e54d1
private def o6q9x107 : List Note := unpackNotes 9 584 64 27 579 69 0xcb6746dcb0e7716612bc0919d6000913e823609b0948d0d6a68118804d84a710e825c277c0024048ceb000078cbb1009084a1db840021166b254d1
private def o6q9x108 : List Note := unpackNotes 8 584 64 27 580 69 0x19581af7f61cee2cc2528943b70801627d046c1361291a1b14d0231009b094e21d05aea2d000484a1db8400922bfd74024a0c4887854d1
private def o6q9x109 : List Note := unpackNotes 8 584 64 27 579 69 0x2ab035efec39dc5984ab0a35c3100242e59e1826c25234352b73cd08136129c43a033ef190009051ae1880022bfd74024a03f6dc854d1
private def o6q9x110 : List Note := unpackNotes 6 584 64 27 580 68 0x4ac0d7bfb0e7716612a851ae188024c9066f826c252343469e6898136129c43ad07d66dc026203f6dc854d1
private def o6q9x111 : List Note := unpackNotes 5 585 64 27 580 68 0x35606bdfd873b8b304a607d66da0092bf70fa09b0948d068f2246f826c253883a90098788a501
private def o6q9x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad31d
private def o6q9x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad31d
private def o6q9x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad31d
private def o6q9x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad31d
private def o6q9x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad31d
private def o6q9x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad31d
private def o6q9x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad31d
private def o6q9x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad31d
private def o6q9x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad31d
private def o6q9x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad31d
private def o6q9x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad31d
private def o6q9x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad31d
private def o6q9x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad31d
private def o6q9x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad31d
private def o6q9x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d29
private def o6q9x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d29
private def o6q9x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d29
private def o6q9x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d29
private def o6q9x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a694
private def o6q9x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2a8
def plan6q9 : List Round := [(10,o6q9x0),(61,o6q9x1),(119,o6q9x2),(348,o6q9x3),(543,o6q9x4),(1166,o6q9x5),(2947,o6q9x6),(3848,o6q9x7),(7809,o6q9x8),(11774,o6q9x9),(14245,o6q9x10),(20332,o6q9x11),(32877,o6q9x12),(50489,o6q9x13),(57691,o6q9x14),(83963,o6q9x15),(105882,o6q9x16),(118326,o6q9x17),(162292,o6q9x18),(197743,o6q9x19),(261426,o6q9x20),(368872,o6q9x21),(433585,o6q9x22),(468962,o6q9x23),(546165,o6q9x24),(588159,o6q9x25),(679364,o6q9x26),(1083936,o6q9x27),(1227083,o6q9x28),(1467814,o6q9x29),(1555421,o6q9x30),(2053685,o6q9x31),(2166190,o6q9x32),(2531555,o6q9x33),(2941299,o6q9x34),(3240818,o6q9x35),(3732271,o6q9x36),(4277607,o6q9x37),(4472013,o6q9x38),(5545264,o6q9x39),(5781200,o6q9x40),(6275577,o6q9x41),(6534330,o6q9x42),(8258831,o6q9x43),(10304056,o6q9x44),(11063491,o6q9x45),(11458577,o6q9x46),(12280398,o6q9x47),(13595036,o6q9x48),(14055844,o6q9x49),(16538025,o6q9x50),(18176960,o6q9x51),(19934794,o6q9x52),(21817143,o6q9x53),(22473252,o6q9x54),(24530581,o6q9x55),(25978498,o6q9x56),(26726033,o6q9x57),(30708545,o6q9x58),(37011975,o6q9x59),(38978966,o6q9x60),(39991354,o6q9x61),(42075163,o6q9x62),(50015053,o6q9x63),(53741324,o6q9x64),(60409697,o6q9x65),(61814515,o6q9x66),(64697512,o6q9x67),(69209634,o6q9x68),(75588028,o6q9x69),(80653661,o6q9x70),(85969737,o6q9x71),(89656928,o6q9x72),(95408521,o6q9x73),(103502487,o6q9x74),(107737340,o6q9x75),(116595554,o6q9x76),(128423603,o6q9x77),(130893217,o6q9x78),(143779788,o6q9x79),(146467188,o6q9x80),(154755766,o6q9x81),(160473625,o6q9x82),(169345680,o6q9x83),(181741270,o6q9x84),(188188231,o6q9x85),(191475284,o6q9x86),(198178383,o6q9x87),(219346552,o6q9x88),(234371394,o6q9x89),(242166869,o6q9x90),(258339575,o6q9x91),(266723142,o6q9x92),(279679019,o6q9x93),(307000902,o6q9x94),(311742141,o6q9x95),(356925699,o6q9x96),(373025107,o6q9x97),(401060175,o6q9x98),(418622279,o6q9x99),(436754938,o6q9x100),(442928057,o6q9x101),(461840496,o6q9x102),(494699149,o6q9x103),(515237580,o6q9x104),(536408990,o6q9x105),(543609010,o6q9x106),(565644440,o6q9x107),(588343089,o6q9x108),(603850478,o6q9x109),(611718133,o6q9x110),(660550758,o6q9x111),(703429984,o6q9x112),(712250315,o6q9x113),(730139562,o6q9x114),(757602647,o6q9x115),(785833279,o6q9x116),(795416501,o6q9x117),(854769496,o6q9x118),(875272801,o6q9x119),(906716613,o6q9x120),(949950439,o6q9x121),(1006145595,o6q9x122),(1052867449,o6q9x123),(1113536148,o6q9x124),(1163928766,o6q9x125),(1202831123,o6q9x126),(1242700611,o6q9x127),(1269825410,o6q9x128),(1325404700,o6q9x129),(1368271485,o6q9x130),(1397421386,o6q9x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q9x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q9x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q9x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q9x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q9x4 : List Note := unpackNotes 44 582 72 72 584 582 0xb4067ea4d008008bc0400400400427c0c508281802002002002399b5771001780c000a06000000001c852002f0000600050300000011215915841004242410042694179
private def o71q9x5 : List Note := unpackNotes 44 583 73 73 584 582 0xa406bf6562010010011780800800800800800857858806008e6ad26ad0000bc00000600501800003911ce200017800501800000300003a124914890164a01a501a2bf90ce9
private def o71q9x6 : List Note := unpackNotes 44 584 74 75 584 582 0x5202e0f8d21578588030045e0200200200200200200200200239ab2a6b480005e00000000000c0e420cad0000bc0000001403000003a1a00c710d01612014030901a5b5743db5
private def o71q9x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb48000000000000001401800d03f15a1a004812016cca8a5e9
private def o71q9x8 : List Note := unpackNotes 44 585 76 77 584 582 0x29014adcb2844020020022f010af0b100180200200200200200239ab245a5280000c05e00000a0060000000390d9ce440000a00605e00180000000000a8e83ec5a43a00480900764a229b0d
private def o71q9x9 : List Note := unpackNotes 44 585 76 77 584 582 0xa405c3fc4a35008008008bc040040040040042bc2c4006008008e6ad29f2d20001780000180000000e447b4a50000bc00001400c00006000003a18f9c880592800c4a03467e2256b3d
private def o71q9x10 : List Note := unpackNotes 44 585 77 78 584 582 0x5b5e88dc48452b10014006008bc040040040040040040040040040047356709b8a4005e00000000003000140060039127e96900178000000a0030000000018064219929402c240480d35b294c7b8d
private def o71q9x11 : List Note := unpackNotes 44 585 77 79 584 579 0x986bc388a40200215e162001400600800800800800800800800855910f8928000a0030000000000001800001bfee29000000000000000a0030000c0023dd2d2002404806b01d55bbc1
private def o71q9x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a0018000000000000003000db738a400480900d6f4aa883f5
private def o71q9x13 : List Note := unpackNotes 44 586 78 80 584 582 0x5a02794fe5883a0100117d780018b10005000c010010010010010010010011cd593b9cf12002f0000140030000000000000ce4308ec3a8000301780000a0018000000000111110b344841100240240298d1d89a61d
private def o71q9x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa789001780000600000000004474600cc3883a004804803b82aace2645
private def o71q9x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001d09c5d3c480592800184a034661ba32fe675
private def o71q9x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e00000000280030000000060190f10de5a8058480480005000634d6cb1bcdf6c5
private def o71q9x17 : List Note := unpackNotes 44 586 80 81 584 579 0x51c671c72148040042bc2c4000a0006008008008008008008008008559fccdfd2400014000c0000000000001800003261b27680000000000000014000c0000c0044eb455d001201201aedc66c0a6f9
private def o71q9x18 : List Note := unpackNotes 44 586 80 82 584 579 0x130c2f0c4429008008578588000a00060080080080080080080080085591c4f1c7a00000000a00060000000003000003f8fbfa4800014000c0000000000000003000c8f6c9da00240240358d347d6072d
private def o71q9x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c0000000000018007ed73fa4800014000604804806b5ec8d69b761
private def o71q9x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e000140006000000000054548dcb471c82a004804804bbc42f66c785
private def o71q9x21 : List Note := unpackNotes 44 586 82 83 584 582 0xb404dda9b76ba068040045e0200200200215e0000c58800050000c010010010011cd593a234e8f4005e0000600001400030000000000721db0e76d8800bc00000a0001800006000000000448461519862210801201200cca5a999fa7ad
private def o71q9x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c000000000300003a123b4fcedb1024059280003094068adebbdcabe7dd
private def o71q9x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c200000000000005000060000180000124e72c9d1e80900940000c12802bcc6e60c52c11
private def o71q9x24 : List Note := unpackNotes 44 587 83 84 584 582 0xa404a41ad483a82157858800018022f010010010010010010010010011cd5919cba33ad00000050000605e000000000000060391047da09250000bc00000000000014000180e868dd799bb6101a02c24012034b621fd6a96cc5d
private def o71q9x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad00000050000600000000000001a4116e8249406801200900b663e17871ac91
private def o71q9x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e0000300000000000088c9199d919d48190024012010d5b76c8baccb9
private def o71q9x27 : List Note := unpackNotes 44 587 84 84 584 582 0xa40545b1d45b4401001001178080080080085785880000c010010011cd59983b9984880005e0000018000028000180000000e45858e585e200017800000050000300000600000021148039483c8b2500001825002401248aecd0ada580ce1
private def o71q9x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce661220000000000050000300000300000000b09fcb0bc425000018250024012158663eeedbad15
private def o71q9x29 : List Note := unpackNotes 44 587 85 85 584 582 0x16809b90acdc8620b4020022f010010010010010010010010010af000019c8b85865c2dd00178000000000030000039145a9ca2da2002f000000000000500001800001800321980f8cc244090049602500000c129a2b4edc584f30d49
private def o71q9x30 : List Note := unpackNotes 44 587 85 85 584 582 0xb404e9aee74d81042010af0000197d880001400006008008008008008008008008008e6acdc83e6e43500178000000000000006039170accb85ba002f0000000000003a1a5166328b6880d2c0120090125b90ab99e774d95
private def o71q9x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e000018000000000004464b84de5c2dd032004802400dcb2ce806822a432adc72dcdb1
private def o71q9x32 : List Note := unpackNotes 45 587 85 85 584 579 0x1515c7a8ae640a804004004004004000060040042cc2d40000a000030040040042bd348969a4650000030000000000280000c0000000074d5b3a6c2800000003000000000000326e3c73721a8190024012006e596740343289b69f544ade5
private def o71q9x33 : List Note := unpackNotes 45 587 86 85 584 579 0x15f15997c57a054020020020020020000300200216616a0000500000c010010010af515c194573a00000600000000000000a00001800009a43b2691940000000300000000a00001800000000c9d344c74d81032004802400dcb2ce806865b33e32c664e19
private def o71q9x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c000253de3fa4d23283093cc14c024f1965966c000030320048024048cdb028b66d24e4d
private def o71q9x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c0021145656515ce812009026a257c4049e60a60121965966c0000303288ee6283bb3f54e81
private def o71q9x36 : List Note := unpackNotes 46 587 87 86 584 582 0x1680a30bbe4617a4108042dc000032fb90000140000180200200200200200200200200239b33cdc8c79b9c800bc000000000000001800000a00000dc8dcf131b9e7a002f000000000000280000300009434be25317c582035300480240512be2024f304f00000602492984233605520ec1
private def o71q9x37 : List Note := unpackNotes 46 587 87 86 584 582 0xa40541553282aba044020020022f010b70b900000300400400400400400473668c2e99185ed0000000c000005000006bc0000000000391e6e1e3cdce40002f000006000000000000005000006a45cb688dcf3d2632cb2cf80c80120000280000301202895f10921682c666467eeed
private def o71q9x38 : List Note := unpackNotes 47 587 87 87 584 581 0x253fbeca7f828110080080080080080080000300200216e1720000140000180200216650551ca0ab08000000300000000014000018000000008c2e19185ed000000005000006000001800000000000a2ed51e6e72c8aae4a010159a3d7cf8004802402895f104284eba6d2e18f21
private def o71q9x39 : List Note := unpackNotes 47 587 87 87 584 582 0x2d013411e66823f401001178080080080080080085d80000317a0000140000180200239b729fdde53fc24005e000000018000000000050000060039141537282ac2002f000000000a00000c0000030000001288c2bd9185ed0a257c45c2479827800003012155c940202a47af9f00090049a43528a774c9b4f51
private def o71q9x40 : List Note := unpackNotes 47 587 87 86 584 582 0x1480b6490e6c9234148040040045e02002002002002002002002176393411ce6823f40002f000000000003000001400001800e4a7f6f94ff090000bc000000000000a00000c0000060252829de5055840048025702895f10127982780000301215b928040551215a4697d8ca8f85
private def o71q9x41 : List Note := unpackNotes 48 587 88 87 584 582 0x29013aed763aed8a064020021762fbd00000180200200200200200200200239b73648f63649220001780000000000723411a63411fa0000000c05e0000000000002800001800b445958828a7f848115d1ebe7c032c5613226c5612e00512be202479827800001809249671e86c79756fbd
private def o71q9x42 : List Note := unpackNotes 50 587 88 87 584 582 0xb404f56dd8f56e280d008008bc040040040042fc000018c100000a000006008008008008e6ecebb578ebb64800bc00000c0000028000018000000000391b24671b24910017800000006000000000c55101546823f41aa71a185251051f11480e0602247af9f0062b0990c5612600000600a257c4249645dbcd216d8fed
private def o71q9x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a0000060000000000180002d478c791b249118ac25c00a257c48d16cbc42a71a18525105022901c0c02247af9f00a96fe0eedbe36a9821
private def o71q9x44 : List Note := unpackNotes 50 588 88 87 584 582 0x1480b060a73060b102163864800000c0117808008008008008008008008008e70d3633393633e80005e0000000000000030391ead9f1eadc90000bc0000000001400000c00001884aa39451d76c900923d7cf808d8ac27400000c62b097002895f108b65e21538d0c292882889aa79469d95b3985d
private def o71q9x45 : List Note := unpackNotes 50 588 88 88 584 582 0x168099f8b799f8bc80a8040045e0200218e00000632400001400000c010010010010010011ce198304d98305a800000300000050000035e000000000000e44d8ca64d8cfa002f00000180000000000000050000030352684a48f56e4a31124070300888f5f3e0062b099062b093000003002895f1045b2f1054e343092d906021f6d1fd889
private def o71q9x46 : List Note := unpackNotes 51 588 89 88 584 582 0x135cc4b1ae62a80a80400400400400400000c00800863864800002800000c010010010c333f16319f8be8000003000000000005000001800000000c1822c60c16a0000000a000003000000600000000000044f09513633ea9094571f5004c612d2f1ee00911ebe7c00c561320c5612e002895f1045b2f5000001854e34305b4efd63157fc18bd
private def o71q9x47 : List Note := unpackNotes 51 588 89 88 584 579 0x4e6a03c73503202a0100100100100100000300200219619a00000a00000300400400431cd730fc6b98b2000000c000000000000002800000c000033f15319f8be800000000c000000005000001800000000ed597460c16a04a2b8fc800000c02412d2f1ee00911ebe7c00c561320c5612e002895f1045b2f1054e34306374c0a33c46398f1
private def o71q9x48 : List Note := unpackNotes 51 588 89 88 584 579 0x27fa84e3fd431015008008008008008000018010010cb0cd00000500000180200200218e73500639a81d0000006000000000000001400000600001ae6178d731640000000060000000000005000001800006f8b2a33f17d02515c7d4012096978f700488f5f3e000000a0000030c561320c5612e002895f1045b2f1054e34306393a7a36ca6e9925
private def o71q9x49 : List Note := unpackNotes 52 588 89 88 584 582 0x5a0283fc0641fe0d009008008bc0400400400400432c00000c66800002800000c010010011ce39fea0d8ff50d4005e0000001800000000002800000c000391cd3f98e6a074005e0000000006000000002800000c00031069afb8d7316422d97882a71a1939494414b4f9f4ba4e378867012d2f1ee00911ebe7c000001400000618ac26418ac25c02263e28c03a09861959
private def o71q9x50 : List Note := unpackNotes 52 588 89 89 584 582 0x2d0126d2b393695b40c4020022f010010010010010010010010cf0000018d1000002800000dce5907f7dc83fc22002f00000000000c000000050000018000721fea058ff50d4005e000000000000030000d42908ed1cd40e831584b80ac2895f1022d97881538d0c0a4a20a07cfa5d01bc43380934bc79800000c02423d7cf8044d6123e3bd664b598d
private def o71q9x51 : List Note := unpackNotes 52 588 90 87 584 582 0x1480d557471555d440859e1a2000000c0117808008008008008008008008008e72e6d2ad89b4ae200017800000000000003000000a000001b941fde7107f8440002f00000000000280000060001c8487dbd90ff50d40248f5f3e02b62b0990c5612e00512be2116cbc42a719f800000629288287cfa5d06f10ce226bce96f6100ccd9c1
private def o71q9x52 : List Note := unpackNotes 52 588 90 88 584 582 0x5202bb301e2ecc0c8088040040045e0219e1a2000000c010010010010010011ce5aaab9d8aaaeaa00000000c0bc00000000003926d2a389b4ae200017800000c0000000000000028000006d451300620ff08852510507cfa5d03788672b096978f700488f5f3e0062b099062b093000000c00a257c4116cbc454d75125664fe0fd9f5
private def o71q9x53 : List Note := unpackNotes 54 588 90 89 584 582 0x2d0133373f8ccdd12008008bc0400400400400400433c00000634400000a00000180200239cb2ecc018bb303a002f000000003000000280000060000000391555cac555755000000028000006bc000000000030000001a89b49fe26d2b88144af88116cbc4ac54e343029288281f3e97406f10ce4a4a51468f9fc3706047af9f0018ac2640c561260000019125a85102883fc1a05208885982c64fe0fda01
private def o71q9x54 : List Note := unpackNotes 55 588 90 88 584 582 0x1480b4c18b8d3063a05201001001178080080080080080080080086b8e4ccdce633374480005e0000000000018000002800000600392ecbf98bb303a00017800000005000000c0000000000180e4aaadc62aabaa8031584e800000618ac25cbc02895f1045b2f1054e343052510507cfa5d0378867094a28d0fe1b83157ea58289b4ae20a65b9404d4513b8691df05a55
private def o71q9x55 : List Note := unpackNotes 55 588 90 88 584 582 0xb405ccaf5c732be101d008008bf6c00000c6e8000028000006008008008008008008008008e75da60c2c698321001780000000000000000672666e5b199ba2400000180bc000000000000014000003001c94e43a45d981d129451a1fc37065e47af9f0031584c8315849800000600512be208b65e20a9c6860a4a20a0f9f4ba2222a92f8a2aaba88088532dca0b4e75546df8475a7d
private def o71q9x56 : List Note := unpackNotes 59 588 90 88 584 580 0x179f81f1e7e0a40740200200200000600400436c37400001400000300400400400400435dccaf3c732be500000000014000003000000000000000c1a60bcc69832100000060000000000000012ae9f4666e89129451a1fc370608f5f3e0062b099062b09700144af8822d97882a719f800000614944141f3e974d57e8148bb303a109118815004b9d4050c0a65b9404ab81568000006012213e1f704846d55e734dbc5aa5
private def o71q9x57 : List Note := unpackNotes 60 588 90 89 584 582 0x14809f5ea6c7d7aa500d008008008bc040043ac3b400000180200200200200239e73cfc098f3f05a0000000019780000000014000003000000391ccaeec732be50000bc000005000000c000000c000000001c8098c6234c19082a71a1814944140f9f4ba5e1bc43382528a341fc3706047af9f0018ac2640c5612e00144af89688e7a74c4666e890115c3788670121188150048750143014cb728092b8156800000601204f87dc108ece0179273ddac9
private def o71q9x58 : List Note := unpackNotes 60 588 90 89 584 582 0xb405205a8e4816a681a8040045e020020020020020020021de0000031e2000005000000c011cf59f5ea3c7d7aa900178000000000c000000a0000018000001c8f3f0063cfc16800bc00000000005000000c000000c00000e4732b731ccaf9400512be25e22d97881538cfc000003052510503e7d2e80de219c129451a0fe1b83023d7cf800c561324aa382f48d30642027c3ee2e2a2e4a0100a83788670121188150048750143014cb728692aa05e07f8e261afd
private def o71q9x59 : List Note := unpackNotes 61 588 91 89 584 581 0x1deadc58715b8b1a06af100000280000030040040040040040040040040040000060040043ad205a6e240b54400000000000060000000000050000006007d7a7f0faf55200000000000002800000300000030000003cfbdd879f82d00144af88116cbc40a9c686052510503e7d2e80de218c00000184a514683f86e0c08f5f3e0031584c84f574943995f2809f0fb9923f2784988985ff6c00000180883788670121188150048750143014cb72825762cf6c626581b31
private def o71q9x60 : List Note := unpackNotes 64 588 91 89 584 581 0x3cd6e03662dc06e40d5ea000005000000600800800800800800800800800800000c00800877ab715dc56e2c880000028000003000000000003000000001205a4e240b54400000000000000180000000050000006007d7a370faf552002895f1022d97881538d0c0a4a20a07cfa5d01bc4318000003094a28d07f0dc1811ebe7c0062b09909b486e879f82d013e1f7047e4f0990d2dcd2c803665e8d1b80de218c000001a25aeb268b29138dc0ea028602996e5086829c8125119546cd59161b61
private def o71q9x61 : List Note := unpackNotes 66 588 91 89 585 582 0x7faef0a0c5de14481aa0200000500000060040020010008004002001000800400000600200107dadc068c5b80de800000280000030000000000030000000015b8ace2b716440000014000001800000000000006000000902cdf1205aa2002895f1022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f00000028000003062b099099873087d7aa9013e1f7047e4f0928f9f4ba0200a4a78f8402d660bd1a3701bc43180000030b5d64d052271b81d4050c0532dca10d0539031327a76d4f8989b95
private def o71q9x62 : List Note := unpackNotes 68 588 91 89 585 579 0x20ec58b1718b163a06a848000014000001801000800400200100080040020010000018008004206bbc273177851a000000a000000c00000000000c000000005b80c98b701bd00000050000006000000000000018000002b7147c56e2c88000002800000302895f1022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f0018ac264240b772240b54404f87dc11f93c207cfa5d000a4a780805acc17a346e037886705aeb26829138dc0ea028602996e9000000621a0a7203aa6dc890faf55203a437886300000062191ed8a0d4f8989ba9
private def o71q9x63 : List Note := unpackNotes 71 588 91 89 585 582 0x16c3dd5a4763ab49040a51100000280000030022f00800400200100080040020010008004730b62c5858c58b210000005000000605e000000000000060000e4bbc263177851a000000a000000c0bc000000000000000301c96e02962dc06f40000014000001831584c978c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a0fe1b8339274ab9456e2c8814cb74800000310d05392f2d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e32b0ae828902d510214cb72808545c94020151c1a63792f0068378867015558470dcd0429bd1
private def o71q9x64 : List Note := unpackNotes 75 588 91 89 585 580 0xbf143ac7e287881480200108d847400000a000000c008004002001000800400200108bbab48bc756922800000280000030000000000000006000018b15ee3162c840000014000001800000000000000000c00bbc21b177851a000000a000000c18ac2640c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83049f75c8b701bd02996e9000000621a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468dc06f10ce0b5d64d052271b850f131456e2c8814cb74800000302a2e4a0100ae8a96e020809d412397a346e037886705aeb26820125d482192f8546e5d3179bfd
private def o71q9x65 : List Note := unpackNotes 78 588 91 89 585 582 0x2d00c6e7f1c8dcfe880e80200117cac00000625a000005000000600400200100080040020010008e64efc50df1f8a1ea002f0000000a000000c0000000000000019c9d5a42e3ab4914000000181780000000000039051886c62c59084a514880000030fe1b832f11ebe7c0062b099031584b800512be2045b2f102a71a1814944140f9f4ba7228d2dc8bbc28d0b5d65100000061489c6e5e3a80a180a65b9421a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468dca4d1679516e037a16baca2000000c0092ea47c750143014cb7290825c3c8120090413e1f7010805acc6c7fa15b02a5b808013a82417a346e2229a6bf2ef0af705c31
private def o71q9x66 : List Note := unpackNotes 82 588 91 90 585 582 0x5201488e10c911c268068020010008bc0200109b84e4000000c0080040020010008e6668dcfdd91b9fd500000000065e00000140000018000000000391f8a1963f143d40002f000000a000000c0000006000000000e43e44798ead24502a719f8000003029288280f9f4ba5e0de219c094a28d03f86e0c047af9f000c56132031584b8002895f13943bf5aa3162c840029296000000c0402d6605e8d1b97837886702d759340a44e3701d4050c02996e5043414e40b6028f004f87dc08fc9e13520c50fa2ef0a340a96e0a000000c009d41205e8d1b95837886702d759340024ba901d4050c02996e5212381292360e894fc013e1f700805acc5444a7508b701bd020d10c82d4000001806820de219c04422059bcf0af705c51
private def o71q9x67 : List Note := unpackNotes 83 588 91 90 585 582 0x9008012008bc0200100080040020010a38524000000c008e686911c1b92238510000bc0000000000c000000e48dcfd591b9fd50000bc00000280000030000000000018000391333fd63f143d40c5612e000a257c4bc22d97a800000302a71a180a4a20a03e7d2e806f10ce04a514681fc3706023d7cf80e4ef34f68ead24505b01458000003009f0fb811f93c25e1f3e974001494f00805acc0bd1a3700de219c0b5d64d029138dc075014300a65b94e55e84e08c58b2101d129d8000003009f0fb80402d665e1fe856c054b7010013a8240bd1a3700de219c0b5d64d00092ea4075014300a65b948422d90d468bbc2890112c3fd0ad86854b70107048232c9e009037886702d75934043a01ce72fc1f8bdc71
private def o71q9x68 : List Note := unpackNotes 85 588 92 90 585 581 0x10000014000000c024010d00801a008004002001000800000600214b4bf055c4bf05c49001200000000000600000000005000000300488e09c488e14400000000000002800000180000000600000b8eecb11b9fd5031584b8002895f10116cbd4000000c0a9c686029288281810fca01cd1a880402d6607f0dc1808f5f3e00733acf43f143d416c051e009f0fb811f93c20684a2a800000181538d0c02016b302f468dc037886702d759340a44e3701d4050c02996e50a5f0a743ab49140744a760000006013e1f700805acc07fa15b0152dc04004ea0902f468dc037886702d759340024ba901d4050c02996e53a82f2c943162c8410193c220000006b82470173b00483fd0ad80a96e024455c1f48b17a346e01bc433816bac9a0120c15e2802420a65b9408744b085d87dbb45c99
private def o71q9x69 : List Note := unpackNotes 83 588 92 90 585 582 0x120100000018048021f00801a68040150046b53513c25c513c2b448000005000000300904e003400000000000c0724bf051c4bf05c44800905e000000000000002800000181c8239341122385107f0dc1808f5f3e02f0c56132031584b8002895f50000003022d97880a9c686029288282f2a76a03f943f9c82a6de511b9fd5052271b80ea0286014cb729790d053d000000305b01478027c3ee047e4f081a128a202a71a180402d6605e8d1b806f10ce725e5dc443f143d4004975203a80a180532dca5e4702534000000c0744a7e009f0fb80402d6603fd0ad80a96e020027504817a346e01bc4339aa318fa10ead2451a234b434000000c3875014300a65b949c100b5980193c1a522022d148c78513f80ff42b602a5b80815707d205e8d1b806f10ce2211747a3743162c7405410193c1a020d1247adc01a08444a910587dbb45ca9
private def o71q9x70 : List Note := unpackNotes 78 588 92 89 585 582 0x130082402000000300db69762e2eb162e30501d2400000030098c09001a6801506aa278418a27856890000014000000c026b000000c2400680000001c98814be25f82e224fa2b35004de100b5983f86e0c08f5f3e0031584c818ac25c002895f1022d97a800000182a71a19cb5e3bea24470a217a346e03788672f2d759341489c6e0750143014cb72843414f4000000c2d80a3c027c3ee08fc9e10684a2881538d0ce4843b3111b9fd50bd1a3701bc4339796bac9a0024bad00000030750143014cb72847025240744a7e013e1f70100b5981fe856c0a96e0272b7925687e287a85e8d1b80de219cbcb5d64d0469686800000183a80a180a65b940402d6600c9e0d04045a283c289fc0ff42b6054b7011d04fd411a43ab490402410de219c04225930a5008965994d18032783424123682a5004863fd0ad8152dc040422aafa699434661ccd
private def o71q9x71 : List Note := unpackNotes 70 588 92 89 582 582 0xf0000000c036d58b8b6c58b8c1407490000014000000c0240f800d3400000300a835513c0ec513c2b448dc91ca00000060121538d0c9d4c7c3900682016b307f0dc1811ebe7c0062b099031584b9c99f2c7225f82e225605e31004854e3432f0805acc17a346e037886705aeb26829138dc0ea028602996e5086829e800000185b01479cb76a56224470a20402d6607fa15b02a5b8097809d4120bd1a3701bc43382d75944000000c0092ea40ea028602996e50cbf34c82d80a3ce560fbb911b9fd50f0a27f03fd0ad8152dc04bcab83ed00000030bd1a3701bc43382d7593411a5a120750143014cb7280805acc0193c1a6ac1e0fa87e287a8b2267a2c0ff42b6054b701090a04080000019f29fd5ac06f10ce3a5aeb26808402d66023c041e8b9692e5e0b329a30064f0688cb5f6175a2e18a1d01
private def o71q9x72 : List Note := unpackNotes 63 588 92 24 581 582 0x26000000090000010000001806dab1714b162e30501d240000040000006013180000002419659c00d342e4a0001508f5f3cd477464c289e15a245702ac00000060135827c3ec250b7aec00d0402d6417a346c06f10cc16bac981489c6c0ea0284e560610c25f82e224e1e408009bc13e1f602016b207fa15a054b700004ea080bd1a3603788660b5d64c0024bac00000060ea0284e5f8cb8c24470a20402d640193c18bc808b440f0a27e07fa15a054b7000ab83ec000000617a346c06f10cc16bac9811a5a100ea0284e560fbb82373faa16653440193c18bcc021300899e8600000060ff42b40a96e0024280f814fead406f10cc16bac980402d640f010784520279d01f8a1ea01208193c1805a41c2ac000000601a08a96e00062330ec20110426ea3a02930a2f8a2e18a1d05
private def o71q9x73 : List Note := unpackNotes 54 588 92 24 581 581 0xcb2d0000000300d687fdca858b8c140742b81560000003009027c3ec216f5d801b540cc4f80543a80a10a598e8144f0ad0e1e40c000000601204f87d8d6742220034f18fc705e8d1b01bc43305aeb2600125d403a80a10f5a13612fc171257371a400920cbe0c1e144fc0ff42b40a96e0015707d017a346c06f10cc16bac9811a5a18000000c1d405085698cf0911c2885994d10064f060601098044cf4503fd0ad02a5b80090a04000000030a7f56a03788660b5d64c11ebaa4075014274448cbc2373faab96653440193c18a9804260080285b0000000cf1fe8568152dc0088cc3b0804413751d03c041e03d566f3cb2a6991d35
private def o71q9x74 : List Note := unpackNotes 51 588 92 26 584 582 0x775eca768b7278d290254c0a65b904821905a000000300db44269a60b1718280e920e56b2c000000c026302996e41219c042001a6881989f00a80de2199a8ebb89c144f0ad120305790000000c026b02996e4122bf1f5801a1e31f8e01fe8568054b700048501f0132d6ca00de2199c93bc0ea12fc1711215372c001378832f83016653440064f0601804260044cf4500ff42b402a5b80024280f8053fab3000000300de219968ad319e1223851009ba8e8078083c4601bfa9c05994d100193c180601098000285b0000000c07fa15a0152dc008890a03e0101667ce0206f10cc0411232f08dcfea81026ea3a020f0107804241b22c70000003009040327830084821a83c01504341a221ab2a6991d3d
private def o71q9x75 : List Note := unpackNotes 44 588 92 26 581 582 0x3a99933b5c9e34a409406f10cc3c10c82d0000001806da2134d3058b8c140749011964a000000601203788663e19c042001a682cfc7f00a81fe8569a8bb28f6144f0ad120f29628000000c02406f10cc9c57e3eb003420cbe0c05994d100193c18060109801133d1403fd0ad39216628825f82e22442b62b002406f10ccbc4197c18026ea3a01e020f000dfd4e02cca68800c9e0c030084c000142d8000000603fd0ad2d254b6f824470a20c29672e80447ff4021487af05c4c77088026ea3a01e020f0883e720a00000031616653440064f06090c021300290265e280120f430682ec460961d69
private def o71q9x76 : List Note := unpackNotes 39 588 92 26 580 582 0x75332676b93c694812a60a96e00241247ac8000001806da402a06058b8c1407491093fe20000006013182a5b8009041c2a800d34167e3f80540193c18d4786f070a278568907e5e820000006013582a5b80090d3504400d0832f83004dd47403c041e023130f80ecdfb700193c18e4a0732e097e0b880265e28013580605a5014b39740223ffa01a0ff100af0f19004dd47403c041e023130f80a76f050000003003278306ca1a846c24470a20120c80eec2a0090429672e808223ffa0190057a8c000000c0241026ea3a020f010780741e3b84c460961d75
private def o71q9x77 : List Note := unpackNotes 34 588 92 26 581 582 0xea4240737278d290250064f060f0491eb2000000601b6900a818162e30501d243049bb800000180480327830f820e1540069a043507802a026ea3a6a3334650513c2b4481b22c700000030090064f06270d3504400d00605a5014b39740223ffa01a0ff100af0f19004dd474b48e6cf1097e0b880b6901001208064f060100c0b4a36074651474273dd00b855f1b5014b39740223ffa110d07f88161a6799c000000c026ea3a1313bc0780488e14406414829a782000000601a0a41c6f04c460961d79
private def o71q9x78 : List Note := unpackNotes 30 588 92 26 580 581 0x25212039b93c69481280327830041c2ac000000601ad1766ed02c5c60a03a036458e000000601200c9e0c034d4110036a1f58d7c02a026ea3a08921220a2785680b69018000000c0240193c1868796470006851fcb880a59cba0111ffd00d07f88034cf348026ea3a34b2d058097e0b883a30250c8044e0746514484e7ba00204204141852ce5d0088ffe808683fc4020835e64000000c1026ea3a0746865a4d6841add9d
private def o71q9x79 : List Note := unpackNotes 27 588 92 26 580 582 0x75143e27b93c694812809ba8e87820e156000000300db45d9bb40b1718280e920057a8c000000c02404dd4747c34d4110034d0488bf6015052ce5d2d1f0fc40289e15a2423b4150000001804809ba8e80f2c8e000d0406b5a3118ab15b10074651404e7ba000420414052ce5d15297b91825f82e20642445fb00a8203c898006423f62300482074651404273dd000c83511260000006012084ea180d6841add9d
private def o71q9x80 : List Note := unpackNotes 23 588 92 26 581 5 0x1c8a1f13dc9e34a40952088ffe82014d3c1000000300db11d2826162e30501d20634f61000000300988223ffa080cfcc2801a60488bf6015101d194524492e718513c2b4203511260000006012b0447ff43821d7ac00340035ad18587560990403c898050bae5ee0e37b7044101d19450d144b0b304bf05c4094003c898002407b766000000300d0018ec68d6841add9d
private def o71q9x81 : List Note := unpackNotes 19 588 92 25 581 70 0xebd2461ee4f1a5204a283a328a1e0a69e08000001806da8e94130b1718280e9211fb1080000018048a0e8ca28f867e61400d34735a9800a8a3ab04c8c9cac10c289e15a2424d0ac00000030090c1d19450510ebd6001a48bead0001212493cc0f7195c0473b7d0b1d58264363032fbae980319dd1
private def o71q9x82 : List Note := unpackNotes 18 588 92 25 580 69 0x97a48c3dc9e34a4094a0e8ca2850cfcc30000000c035a6a30ac0b1718280e9424d0ac0000003009283a328a1443af58006c41ad77c00a947560990a9713aa0a2785681a467d000000180481d1945121ad77c00a84924f303dc65700062d400eac1320ba68ece980319dd1
private def o71q9x83 : List Note := unpackNotes 17 588 92 25 580 70 0xebd2461ee4f1a5204a981e44c01203dbb30000001806cab683a60b1718280e9239eaa38000001804b60791300482ee76400d141ad77c00a8a24927988b352344289e15a0c831f2000000601203c8980035aef80150468ab424371bea00909249e608e2d46e980319dd1
private def o71q9x84 : List Note := unpackNotes 14 588 92 25 581 70 0x7590dbbb7278d29025144924f30f01edd98000000c03655b41d3058b8c14074506e37cc000000c024512493cc4c1773b2006b25458790054f1fadc5445424a4e144f0ad00bd1a5000000300909249e62231b140012835e5f2e980319dd1
private def o71q9x85 : List Note := unpackNotes 11 64 92 26 580 70 0x3a6436eedc9e34a44930468ab40224325973800000183428958f0858b8c143831a7d4d20000006085823455a0112153da6c0c48a8b0f2050092663809265072d0a2785483341e723ee9803190dfc
private def o71q9x86 : List Note := unpackNotes 10 588 92 26 580 69 0x24c86dddb93c6948129411a2ad050a9ed32000000601b142b4ee82c5c60a03a31885c36000000601250468ab401c21fa003402ee85002a024998e24e88098fdcf3c1e05
private def o71q9x87 : List Note := unpackNotes 9 588 64 25 580 68 0x12c86ddd8e67c6ca012a8468ab40050e10fd8040375886ce405c5e38201d06de7160201208d1568009249e43800108124cc7000e880983fb9f3e0e05
private def o71q9x88 : List Note := unpackNotes 9 588 64 25 579 69 0x32ada4cc8e67c6ca01294124cc7002c3843f60100d8b10d9c80b8bc70403a00585a40402409266380022327b0001086a5c23000b2ee763fb9f3e0e05
private def o71q9x89 : List Note := unpackNotes 8 588 92 25 580 69 0x32ada4ccb93c694812bc39a5601209d7188000001806b670e16f42c5c60204a0e6958000f1a6202103cd3f6066fc4efdcf3c1e05
private def o71q9x90 : List Note := unpackNotes 7 588 92 25 580 69 0x1540ce8f5c9e34a4094a0f34fd8b04eb8c4000000c0362ef8d6b0b1718081281e69fb1232182e01280eecf2fdcf3c1e05
private def o71q9x91 : List Note := unpackNotes 5 64 64 25 580 68 0x2a06747a399f1b2824a0f34fd800148bd1ac8020cdc046b902e2f1c01300eecf23fb9f3e00e82
private def o71q9x92 : List Note := unpackNotes 4 588 64 25 580 68 0x25033a3d1ccf8d940255518ae380041820940403538f7a6444ffd6e0e51
private def o71q9x93 : List Note := unpackNotes 4 588 64 25 579 68 0xd2dfd624733e36500947d736d0008304128080698f7a6444ffd6e0e51
private def o71q9x94 : List Note := unpackNotes 4 588 64 25 579 67 0x52dfd624733e36500947d736d000486aa18080691a478244ffd6e0e51
private def o71q9x95 : List Note := unpackNotes 4 588 64 25 579 68 0xd066dca8733e3650094149d13000486aa18080691a478244ffd6e0e51
private def o71q9x96 : List Note := unpackNotes 4 588 64 24 579 67 0x50cdb950e67c6ca012852744c001ac288c04034f47c6244ffd6e0e51
private def o71q9x97 : List Note := unpackNotes 4 588 64 23 579 67 0x519b72a1ccf8d94025149d13000721db00201a50636644ffd6e0e51
private def o71q9x98 : List Note := unpackNotes 4 588 64 23 579 68 0xd6d82581ccf8d94025154883800721db00201a50636644ffd6e0e51
private def o71q9x99 : List Note := unpackNotes 3 64 349 23 580 68 0x96d8258393c694892473ee8020a0c6cd13fd6c10ea8
private def o71q9x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b0728
private def o71q9x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b0728
private def o71q9x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9742
private def o71q9x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
private def o71q9x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9742
def plan71q9 : List Round := [(10,o71q9x0),(61,o71q9x1),(119,o71q9x2),(348,o71q9x3),(543,o71q9x4),(1166,o71q9x5),(2947,o71q9x6),(3848,o71q9x7),(7809,o71q9x8),(11774,o71q9x9),(14245,o71q9x10),(20332,o71q9x11),(32877,o71q9x12),(50489,o71q9x13),(57691,o71q9x14),(83963,o71q9x15),(105882,o71q9x16),(118326,o71q9x17),(162292,o71q9x18),(197743,o71q9x19),(261426,o71q9x20),(368872,o71q9x21),(433585,o71q9x22),(468962,o71q9x23),(546165,o71q9x24),(588159,o71q9x25),(679364,o71q9x26),(1083936,o71q9x27),(1227083,o71q9x28),(1467814,o71q9x29),(1555421,o71q9x30),(2053685,o71q9x31),(2166190,o71q9x32),(2531555,o71q9x33),(2941299,o71q9x34),(3240818,o71q9x35),(3732271,o71q9x36),(4277607,o71q9x37),(4472013,o71q9x38),(5545264,o71q9x39),(5781200,o71q9x40),(6275577,o71q9x41),(6534330,o71q9x42),(8258831,o71q9x43),(10304056,o71q9x44),(11063491,o71q9x45),(11458577,o71q9x46),(12280398,o71q9x47),(13595036,o71q9x48),(14055844,o71q9x49),(16538025,o71q9x50),(18176960,o71q9x51),(19934794,o71q9x52),(21817143,o71q9x53),(22473252,o71q9x54),(24530581,o71q9x55),(25978498,o71q9x56),(26726033,o71q9x57),(30708545,o71q9x58),(37011975,o71q9x59),(38978966,o71q9x60),(39991354,o71q9x61),(42075163,o71q9x62),(50015053,o71q9x63),(53741324,o71q9x64),(60409697,o71q9x65),(61814515,o71q9x66),(64697512,o71q9x67),(69209634,o71q9x68),(75588028,o71q9x69),(80653661,o71q9x70),(85969737,o71q9x71),(89656928,o71q9x72),(95408521,o71q9x73),(103502487,o71q9x74),(107737340,o71q9x75),(116595554,o71q9x76),(128423603,o71q9x77),(130893217,o71q9x78),(143779788,o71q9x79),(146467188,o71q9x80),(154755766,o71q9x81),(160473625,o71q9x82),(169345680,o71q9x83),(181741270,o71q9x84),(188188231,o71q9x85),(191475284,o71q9x86),(198178383,o71q9x87),(219346552,o71q9x88),(234371394,o71q9x89),(242166869,o71q9x90),(258339575,o71q9x91),(266723142,o71q9x92),(279679019,o71q9x93),(307000902,o71q9x94),(311742141,o71q9x95),(356925699,o71q9x96),(373025107,o71q9x97),(401060175,o71q9x98),(418622279,o71q9x99),(436754938,o71q9x100),(442928057,o71q9x101),(461840496,o71q9x102),(494699149,o71q9x103),(515237580,o71q9x104),(536408990,o71q9x105),(543609010,o71q9x106),(565644440,o71q9x107),(588343089,o71q9x108),(603850478,o71q9x109),(611718133,o71q9x110),(660550758,o71q9x111),(703429984,o71q9x112),(712250315,o71q9x113),(730139562,o71q9x114),(757602647,o71q9x115),(785833279,o71q9x116),(795416501,o71q9x117),(854769496,o71q9x118),(875272801,o71q9x119),(906716613,o71q9x120),(949950439,o71q9x121),(1006145595,o71q9x122),(1052867449,o71q9x123),(1113536148,o71q9x124),(1163928766,o71q9x125),(1202831123,o71q9x126),(1242700611,o71q9x127),(1269825410,o71q9x128),(1325404700,o71q9x129),(1368271485,o71q9x130),(1397421386,o71q9x131)]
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
private def o6q10x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q10x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q10x2 : List Note := unpackNotes 26 582 69 70 582 70 0x141028205040a0817b02fa28c28205040a08bc1028235dc3c800051800000000c18280084ba8281
private def o6q10x3 : List Note := unpackNotes 36 582 70 71 583 582 0x227020cd01002004008010020047b9c9d2482f00000050c000000544590201818050c080200802008020080200802ca2ea08281
private def o6q10x4 : List Note := unpackNotes 42 582 71 72 584 582 0x43e021a68081aa010011cc7abf1241380cd000000001e8a4905e0000c000a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q10x5 : List Note := unpackNotes 44 582 72 73 584 582 0x225a749d4e207c1a6806a801c88ee248270140cd000000c0001e89252480178000180140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q10x6 : List Note := unpackNotes 44 582 72 74 579 582 0x9441d4e207c1a6805035400e401b89209c02819a00000006001e885292400bc000006000000325546408020180600200802008020080200802e14175040281
private def o6q10x7 : List Note := unpackNotes 44 582 72 75 579 581 0x2a077538800da806a80003d71240d005033400030000000914529240003000000140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q10x8 : List Note := unpackNotes 44 582 72 76 579 582 0x94a9c40f834d00281aa00180e41fae24827002819a0000c0000007a36929240001978000002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q10x9 : List Note := unpackNotes 44 582 72 76 579 582 0x1928306a7103e0d3400a06a8006039190b89209c00a066800030000001e91f4a49002f0000018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q10x10 : List Note := unpackNotes 44 582 72 77 579 582 0x4a172d4e207c1a6806a801c886ae2482700140cd000000006001e928252482f0000001800140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q10x11 : List Note := unpackNotes 44 582 72 77 579 581 0x2a1fcd4e20036a01aa0008f971240d00140cd00060000000093814a49000600000000503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q10x12 : List Note := unpackNotes 44 582 72 78 579 581 0x2a22f6a71001b500d500036f5c4900031a00140cd000000000921f2524800000000140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q10x13 : List Note := unpackNotes 44 582 72 78 579 582 0x128d81a9c40f80031a68005035400e485ab89200064e00140cd000000001e984d2924000cbc00000002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q10x14 : List Note := unpackNotes 44 582 72 79 579 582 0x4a20f353881f00031a6800281aa0072300ae2482700cd000000001e93b094920bc00000300000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q10x15 : List Note := unpackNotes 44 582 72 79 579 582 0x4a2f9353881f069a01aa00724e32e24827000503340000000c0001e9e469492005e00000180005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q10x16 : List Note := unpackNotes 44 582 72 79 579 582 0x4a4dbb53881f069a000a06a80000672788ae24827000503340000000c0001ea29a94920bc000000180005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q10x17 : List Note := unpackNotes 44 582 72 80 579 581 0x2a3c09a9c4006d4035400113b5c49034000a06680006000000009326494920001800000000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q10x18 : List Note := unpackNotes 44 582 72 80 579 581 0x2a44b1a9c4006d403540019205c490000c6800140cd00000000093f8e9492000000000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q10x19 : List Note := unpackNotes 44 582 72 80 579 581 0xa99116a710000c036a00050354001fb55c49034000a06680000000000189470a9492000000000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q10x20 : List Note := unpackNotes 44 582 72 81 579 582 0x4a3f4ed4e207c00031a68000a06a801c91b9ae2482700cd000000001e985da524800001978000000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q10x21 : List Note := unpackNotes 44 582 72 81 579 582 0x4a46c8d4e207c1a6806a801c9854ae24827000140cd0000600000001e9db1252482f000000018000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q10x22 : List Note := unpackNotes 44 582 72 82 579 582 0x128c269a9c40f834d00d500391da82e248270000a06680000000018007a4e854a49002f000000180000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q10x23 : List Note := unpackNotes 44 582 72 82 579 581 0x2a3b416a71001b500d50004e735c490340002819a0000600000000937672524800000c00000000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q10x24 : List Note := unpackNotes 44 582 72 82 579 582 0x1293991a9c40f834d00d50039375e2e248270000a066800000c0000007a82404a490000019780000000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q10x25 : List Note := unpackNotes 44 582 72 82 579 581 0xa9bab5a9c4006d4035400208b971240d00cd00000000094670a524800000c00000000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q10x26 : List Note := unpackNotes 44 582 72 82 579 582 0x4a821f6a7103e0d34035400e5199eb89209c0002819a0000600000001ea905129240000cbc000000002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q10x27 : List Note := unpackNotes 44 582 72 83 579 582 0x4a4660353881f069a01aa007252012e248270000503340000600000001e961649492005e00000018000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q10x28 : List Note := unpackNotes 44 582 72 83 579 581 0x2a51f9b538800da806a8002c28171240d0000503340000600000000933069292400000300000000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q10x29 : List Note := unpackNotes 44 582 72 83 579 582 0x4a5848b53881f069a01aa007266042e248270000503340000600000001ea8b569492000032f000000000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q10x30 : List Note := unpackNotes 44 582 72 83 579 582 0x4a65fcb53881f069a01aa0072a2ccae2482700cd000000001eae15c94920bc0000003000000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q10x31 : List Note := unpackNotes 44 582 72 84 579 582 0x4a51629a9c40f834d00d500392e138b89209c0000a06680000001800001e9b9044a4905e0000000c000000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q10x32 : List Note := unpackNotes 44 582 72 84 579 581 0xa9708d6a71001b500d50006e3c971240d00cd00000000093a6ae9492000018000000000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q10x33 : List Note := unpackNotes 44 582 72 84 579 581 0xa9b8e36a71000000636a000050354001d3455c4900000c68000140cd00000000094d21c94920000000000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q10x34 : List Note := unpackNotes 44 582 72 84 579 582 0x129d3366a7103e000031a68000140d500394d1fab89200001938000140cd000000001ea8add4a4900000cbc000000000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q10x35 : List Note := unpackNotes 44 582 72 84 579 582 0x12a68ee6a7103e0d34035400e54565ae2482700002819a00001800000007abe299292400bc0000001800002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q10x36 : List Note := unpackNotes 44 582 72 85 579 582 0x4a51578d4e207c1a6806a801c97c4a2e248270000140cd000000000c0001e9b9e2a52482f00000000180000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q10x37 : List Note := unpackNotes 44 582 72 85 579 582 0x4a5f10ad4e207c1a680000a06a801c9b9d92e248270000140cd00000000006001e9e6e2a52480178000000180000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q10x38 : List Note := unpackNotes 44 582 72 85 579 581 0x2a6e748d4e20036a01aa000f36cd71240d0000140cd000006000000009461714a49000000300000000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q10x39 : List Note := unpackNotes 44 582 72 85 579 582 0x4a79b48d4e207c1a6806a801ca30afae248270000140cd00000600000001ea82a725248000032f000000000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q10x40 : List Note := unpackNotes 44 582 72 85 579 582 0x4a8c2a0d4e207c1a6806a801ca829e2e248270000140cd00000600000001ea9fdc252480178000000180000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q10x41 : List Note := unpackNotes 44 582 72 85 579 582 0x4aa0a5ad4e207c1a6806a801ca9fd32e248270000140cd00000000006001eb411b25248017800000c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q10x42 : List Note := unpackNotes 44 582 72 85 579 582 0x4aa7f2ed4e207c1a680000a06a801cb4111ae248270000140cd00000000006001eb648da52482f00000000180000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q10x43 : List Note := unpackNotes 44 582 72 86 579 582 0x253410a353881f069a0000140d50039364842e2482700000a066800000000018007a75da84a49002f00000001800000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q10x44 : List Note := unpackNotes 44 582 72 86 579 582 0x94d91f2d4e207c1a6800005035400e4ebb2ab89209c00002819a00000000006001e9eada1292400bc000006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q10x45 : List Note := unpackNotes 44 582 72 86 579 582 0x94ebb0cd4e207c1a6800005035400e4f56aab89209c00002819a00000000006001ea6c6592924178000000006000002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q10x46 : List Note := unpackNotes 44 582 72 86 579 581 0x2a7ab476a71001b500d50009b1845c4903400002819a00000600000000960c11a52480000180000000000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q10x47 : List Note := unpackNotes 44 582 72 86 579 581 0x2a9b1756a71001b500d5000c18115c490000031a0000140cd000000000967e2a252480000000000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q10x48 : List Note := unpackNotes 44 582 72 86 579 581 0xab06009a9c400000c036a0000140d5000cfc425c4903400002819a0000000000001896b986252480000000000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q10x49 : List Note := unpackNotes 44 582 72 87 579 582 0x4a67e1a3538800000c7c1a680000281aa00726b97d2e24800000c9c0000140cd000000001e9cd3fa94920000032f0000000000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q10x50 : List Note := unpackNotes 44 582 72 87 579 582 0x4a6b975b53881f0000031a680000281aa0072734f5ae2482700cd000000001e9fea0694920bc0000000300000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q10x51 : List Note := unpackNotes 44 582 72 87 579 582 0x4a734ee353881f069a01aa00727fa78ae248270000050334000000000c0001ea0fef49492005e00000001800000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q10x52 : List Note := unpackNotes 44 582 72 87 579 582 0x129fe9c4d4e207c1a680000281aa007283fb3ae24827000005033400000000006001ea6d2a69492005e0000030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q10x53 : List Note := unpackNotes 44 582 72 87 579 582 0x12a0feb0d4e207c1a680000281aa00729b4a02e24827000005033400000000006001eaaab9694920bc000000001800000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q10x54 : List Note := unpackNotes 44 582 72 87 579 582 0x12a6d262d4e207c1a680000281aa0072aaadc2e24827000005033400000000006001eaecbfa9492005e0000000180000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q10x55 : List Note := unpackNotes 44 582 72 87 579 582 0x12aaab52d4e207c1a680000281aa0072bb2f52e248270000050334000000000c0001eb3373294920bc0000000018000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q10x56 : List Note := unpackNotes 44 582 72 87 579 581 0x2abb2ee3538800da806a800666e1d71240d00000503340000060000000096982fd29240000060000000000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q10x57 : List Note := unpackNotes 44 582 72 87 579 582 0x4accdbc353881f069a01aa0072d3056ae24827000005033400000600000001eb995de94920000001978000000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q10x58 : List Note := unpackNotes 45 582 90 90 584 582 0x3eb658141d960506cdd69dee91a39605316503e0d34000000d500390e656ea0000389209c000002800000668000001800000007a1e7e014000029241780000000006000000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q10x59 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd89e4e8e396053165001b500000035400079f7bd00001c4903400000280000066800000180000000243ebd40800005248000001800000000000a000001800000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q10x60 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd89de1c9b96053165001b50000003540007d7a3900001c4900000031a000001400000334000000002448169480000524800000000000140000030000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q10x61 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b36276a687e5814c594000000c036a000001400000354000902ce100001c49034000002800000668000000000000062456e2b480000524800000000000140000030000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q10x62 : List Note := unpackNotes 45 582 90 90 579 581 0x30960507658141b36271f9dce5814c594006d40000028000006a80000000c0adc52100001c4903400000280000066800000000000006245b80ca80000524800000000000140000030000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q10x63 : List Note := unpackNotes 45 582 90 90 579 582 0xc3d2c0a0ecb028366ea6a93cce5814c594000000c7c1a68000005000000d5003916e029a0000389200000064e000001400000334000000007a2ef099400002924000000cbc0000000000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q10x64 : List Note := unpackNotes 45 582 90 90 579 581 0x30960507658141b3626844c1e5814c594000000c036a000001400000354000bbc21d00001c4900000031a000001400000334000000002462c57c800005248000001800000000000a000001800000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q10x65 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b028332c0a0d9ba99c52379605316503e000000c69a00000140000035400e462c55880000e24827000000334000000007a3ab487400002924000000cbc0000000000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q10x66 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea64a269e5814c5940f834d00000035400e47568ea80000e24827000000a0000019a000000600000001e8fc50cd00000a49002f0000000018000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q10x67 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba96d42839605316503e0d34000000d500391f8a10a0000389209c000002800000668000000000018007a46e7eb40000292400bc00000000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q10x68 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd895bc3d396053165001b50000003540011b9f6500001c490340000028000006680000000c00000024911c148000052480000000c0000000000a0000018000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q10x69 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba93c74f39605316503e0d340000028000006a800000180e4911bf080000e24827000000a0000019a000000030000001e92fc14d00000a4900000001978000000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q10x70 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba935dc779605316503e0d34000000d5003925f820a0000389209c000002800000668000001800000007a513c214000029241780000000006000000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q10x71 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea4a14d4e5814c5940f834d00000035400e4a2781e80000e24827000000a0000019a000000000006001e962e2dd00000a49002f0000000018000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q10x72 : List Note := unpackNotes 45 582 90 90 579 582 0x1e960507658141b37522648372c0a62ca07c1a68000005000000d500392c5c5220000389209c000002800000668000000000300007a5eaad74000029241780000000006000000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q10x73 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd88f531c396053165001b50000003540017aab1500001c490340000028000006680000018000000024c9d070800005248000001800000000000a00000180000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q10x74 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea375a50e5814c5940f834d00000035400e4c9d04c80000e24827000000334000000007a693c26400002924000000cbc0000000000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q10x75 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea311cefe5814c5940f834d00000035400e4d2782880000e24827000000a0000019a000000600000001e9bff19100000a49002f0000000018000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q10x76 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba8b324079605316503e0d34000000d5003937fe2920000389209c000002800000668000000000300007a797c794000029241780000000006000000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q10x77 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd44c1187cb0298b281f069a00000140000035400e4f2f8cc80000e24827000000a0000019a000000000006001e9f9d3dd00000a49002f0000000018000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q10x78 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd887222bb96053165001b5000000354001f9d39500001c49034000002800000668000001800000002511b5608000052480000000c0000000000a000001800000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q10x79 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea179030e5814c5940f834d00000035400e511b53c80000e24827000000a0000019a000000030000001ea5af32900000a4900000001978000000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q10x80 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba834a9df9605316503e0d34000000d500394b5e5c20000389209c000002800000668000001800000007a99a2dc4000029241780000000006000000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q10x81 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea00b7a265814c5940f834d00000035400e533459480000e24827000000a0000019a000000000006001eaa30c1d00000a49002f0000000018000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q10x82 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd880e76d196053165001b5000000354002a30bd500001c49034000002800000668000001800000002557d5148000052480000000c0000000000a000001800000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q10x83 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba84af77d9605316503e0d34000000d5003955f53c20000389209c000002800000668000001800000007ab5a519400002924000000cbc0000000000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q10x84 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea15e56265814c5940f834d00000035400e56b4a0e80000e24827000000a0000019a000000600000001eaf16cd100000a49002f0000000018000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q10x85 : List Note := unpackNotes 44 582 90 90 580 582 0x7a58141d960506cdd43f3fe2cb0298b281f069a0000006a801caf16c8900001c4904e000001400000334000060e8928183a24e001eb1b145900000a4905e00000000018000000a000001802536e7a094db9d8002ae44d474000019020efb89c0c0000018000000a00000181004c16dc280982db8301004012edc6c2025db8d7c04010067738bc500000175
private def o6q10x86 : List Note := unpackNotes 44 582 90 90 579 581 0x4b0283b2c0a0d9b1132b0632c0a62ca0036a0000006a800636282200003892068000005000000cd0000003000129b73d04a6dcec0012d551b9400002924000000c00060b6e14182db8300000014000003005db8d84176e35f0003bee8a50000064139390f204d02c27810e99a2e00000182014125a92050496a38100805601ff2815807fc604022d0be540acecaf900000175
private def o6q10x87 : List Note := unpackNotes 43 582 90 91 580 581 0x12c0a0ecb028366c430bfee65814c594006d4000000d50006aa8d3a0000389200000031a305b7120000019a182db830000bb71b08176e35f0004ac45886800005248681613c03a668d8010496a482092d470000000a000001802c03fe505807fc6001685f2a0ce681d400001904a315c7408a438e98116b41ab000000c103cd3f702678ebaa046aa8b1c086a5c23810734ac10327306864484092663c08d02c2781264403d00000175
private def o6q10x88 : List Note := unpackNotes 38 582 90 91 580 582 0xf258141d960506cdd43f4c9165814c5940f834d00000035400e4dce2d74000071241390a92b6800000668681613c03a668d8010496a482092d47000e5a187ce400002924049331e0681613cac34d757c1462b8e814871d302d683560000018079a7ee0cf1d7540d5516380d4b84700e69582229d6d9b200000c81d04eb8c60000019a0869aeaf80ca285c751208b5a0d78081e69fb80c9a780891a0c858c3a900000179
private def o6q10x89 : List Note := unpackNotes 33 583 90 92 580 582 0x78960507658141b1ba846ddc165814c54a07c0d34000000ca802092d493911ec66880000e2240734ac1270d3c0468000006341a0584f00d35d5f028c571d05eebb2908a26eab003cd3f7033c75d52920635048000052240734ac11b0d02c278e87d736d40433b42ca2e3bacb7f00d35d5b000000ca8a315c742e473cf15c2403cd3f70919e3aea80c8fd72b0800002a44190bd1ac50d041a6babe03a25717d2000002c9
private def o6q10x90 : List Note := unpackNotes 30 583 90 26 581 582 0x3c9605074b0283637516e5ef52c0a62a501e69fb1f0bd1ac41a683d397e000000ca834d757828c571c6a5db57100000711203cd3f64634f01180000031a149a93809dadb181f5cdb414fa71c075bc68a034d757828c571c3a979118000002912081e69fb01149a938020a4e8980415be510086864fb0b276b6c20000018d1f5cdb40e27165dc241a6babc1462b8e018b102eac00000ce9
private def o6q10x91 : List Note := unpackNotes 30 583 93 28 583 581 0x1de941ddbf0cec5329401e69fb018a977012c0a0d8d8859207d04b0298a9401e69fb00d3c0440da82a8d3e4000000654069aeaf01462b8e025e443c0000038890079a7ec683e62d9800000063406864fb013b5b6300fae6da2229f4e381633ba7af0069aeaf01462b8e02f9426200000148908079a7ec081a193ec080a4e898089035533c09084ed6d840000006083eb9b680809c9a54242069aeaf021462b8e020a0a8de000000ce9
private def o6q10x92 : List Note := unpackNotes 25 583 64 28 580 582 0xca68c93d5873b8b312828c571c003c04c03cc1361291a3750b240fa04d84a71250518ae3800f824355140069a0aa34f9012a07d736d00029f4e38006205f73f738120a315c7001f0358511808d01a193ec000149d13001d12a04c20013935a11ab001207d736d001114fa71c000101dc5170a090643771a4800483220c104e003410149d1400819090d545001a083eb9b68000c8411f71066d
private def o6q10x93 : List Note := unpackNotes 22 583 64 28 581 582 0x652afc082c39dc598940fae6da001e02601e609b0948d1b886bf1aa026c25389281f5cdb4006c121aa8a0034d0395e37009500a4e8980012a04c2002100a17a19c0903eb9b6800981ac288c046b2108579a002602a9107002a1825cd0001e28864f700120149d13000d12a04c2000104367710a09062083a000029410149d13000101b7d17066d
private def o6q10x94 : List Note := unpackNotes 19 584 93 28 581 581 0x12afc08386762992503eb9b68026cd3204b028361b10d7e35409605314940fae6da006b0a2506c4050832600000031500a4e89809502610021b3af800000e212d07d736d0101c876c0000000c342036bf630202a9107021825cd00e2133215048052744c04a8130806216740a8000003d9d
private def o6q10x95 : List Note := unpackNotes 19 584 93 28 579 70 0xca218ce370cec5324a280a4e8983c1366990258141b0dc4502e6b825814c52514052744c3606b0a25069a0fd364e00000018a8a02a9107050c12e68088561edc800000e2120149d13001c876c0000000c34176bebc00b29745012e91a201bf66e7048055220e0304b9a0016740a8000003d9d
private def o6q10x96 : List Note := unpackNotes 19 584 93 28 579 69 0x1510c671b867629925280a4e89828303ffa04b028361b1140b9ae0960531494a0293a260a0390ed606c4066a464000000315280aa441c286097340288897e3800000e2120149d130032ba3f0000000c3408074fa00b29745012e91a201999bc7048055220e0304b9a0011baa68000003d9d
private def o6q10x97 : List Note := unpackNotes 17 584 64 28 580 581 0x2218ce35873b8b30940293a260002ca31c81361291a1b1140b9ae04d84a71128052744c000195d1f00036209d2c6f011500aa441c000c12e680002f2de303809080a4e89800190156ad60111082ca5d1400109748d100020f582cb0009080aa441c001916c19081ea1
private def o6q10x98 : List Note := unpackNotes 15 584 64 28 580 70 0x65064d0bec39dc5984a280aa441c0078594639026c2523436d16a9f4504d84a71128a02a9107002e065747c000d2407d49f8022a282ca5d1400284ba46880068d1aa578e02402a910700240fa93f0045520721dac001a0594ba28001184dda1ea1
private def o6q10x99 : List Note := unpackNotes 12 584 64 28 580 70 0x19419342fb0e77166128a12e91a2001e00bf63a09b0948d0d945aa7d14136129c44a284ba468800783ceb8b40034501f527e008a9a0a68b6400031083fc00064f5960e025a09a4594024a9065b6941ea5
private def o6q10x100 : List Note := unpackNotes 11 584 64 27 580 69 0x32f54c442c39dc5984a50a68b64003c02fd8e826c2523437a6ba8990136129c44a50a68b64001c3ceb8b400352272f858022a033ba72000400ef000021bdc963809482ad3201cc9
private def o6q10x101 : List Note := unpackNotes 10 584 93 27 580 69 0x15ea988870cec5324a50a68b640a070b7c0258141b0d89aea2640960531494a14d16c801d952541a08fbcee00000018a80cee9c80801de00948d5f6c00000a9d1
private def o6q10x102 : List Note := unpackNotes 10 584 93 27 579 69 0x2bd53110e19d8a6494a14d16c8142d6d5e04b028361b135d44c812c0a6292829a2d9002250b083403e9fba000000315019dd3901003bc0048d5f6c00000a9d1
private def o6q10x103 : List Note := unpackNotes 10 584 93 27 579 69 0xcb9bc897e19d8a6494a06774e43c2d6d5e04b028361b93d015ba12c0a629280cee9c802250b0834179091400000031501aa481808d6ace048d5f6c00000a9d1
private def o6q10x104 : List Note := unpackNotes 10 584 93 27 579 69 0x2b9bc897e19d8a6494a06774e41439da2b04b028361b13d015ba12c0a629280cee9c8036144203404bf11e00000031501aa481808d6ace048d5f6c00000a9d1
private def o6q10x105 : List Note := unpackNotes 9 584 64 27 580 69 0x2b9bc897b0e7716612940cee9c8005198329209b0948d0d89e80add04d84a711280cee9c80090d533e202420354903000235ab3800246afb654d1
private def o6q10x106 : List Note := unpackNotes 9 584 64 27 579 69 0x156ce8db961cee2cc25281aa481801633065241361291a1b5439193009b094e22501aa4818002968f7c0242182273d0000919d6000246afb654d1
private def o6q10x107 : List Note := unpackNotes 9 584 64 27 579 69 0x156ce8db961cee2cc25281233ac001627d046c1361291a1b1439193009b094e22501233ac0001e32ec4024212876e10002a6082000167e4aa54d1
private def o6q10x108 : List Note := unpackNotes 8 584 64 27 580 69 0x2ab035efec39dc5984a512876e1002c4fa08d826c2523436ab0beed4136129c44a12876e100248aff5d0092828d70c400167e4aa54d1
private def o6q10x109 : List Note := unpackNotes 8 584 64 27 579 69 0x45606bdfd873b8b3094a146b86200385cb3c304d84a4686b5617dda826c2538894146b8620008aff5d009280facdb40007e213654d1
private def o6q10x110 : List Note := unpackNotes 6 584 93 27 580 68 0x15606bdff0cec5324aa146b86269920cdf0960506c35ae379ee84b029829a03eb36d00fc426c00000a9d1
private def o6q10x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c0a2004c3c454d1
private def o6q10x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad321
private def o6q10x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad321
private def o6q10x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad321
private def o6q10x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad321
private def o6q10x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad321
private def o6q10x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad321
private def o6q10x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad321
private def o6q10x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad321
private def o6q10x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad321
private def o6q10x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad321
private def o6q10x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad321
private def o6q10x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad321
private def o6q10x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad321
private def o6q10x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad321
private def o6q10x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d2d
private def o6q10x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d2d
private def o6q10x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d2d
private def o6q10x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d2d
private def o6q10x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a696
private def o6q10x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2aa
def plan6q10 : List Round := [(10,o6q10x0),(61,o6q10x1),(119,o6q10x2),(348,o6q10x3),(543,o6q10x4),(1166,o6q10x5),(2947,o6q10x6),(3848,o6q10x7),(7809,o6q10x8),(11774,o6q10x9),(14245,o6q10x10),(20332,o6q10x11),(32877,o6q10x12),(50489,o6q10x13),(57691,o6q10x14),(83963,o6q10x15),(105882,o6q10x16),(118326,o6q10x17),(162292,o6q10x18),(197743,o6q10x19),(261426,o6q10x20),(368872,o6q10x21),(433585,o6q10x22),(468962,o6q10x23),(546165,o6q10x24),(588159,o6q10x25),(679364,o6q10x26),(1083936,o6q10x27),(1227083,o6q10x28),(1467814,o6q10x29),(1555421,o6q10x30),(2053685,o6q10x31),(2166190,o6q10x32),(2531555,o6q10x33),(2941299,o6q10x34),(3240818,o6q10x35),(3732271,o6q10x36),(4277607,o6q10x37),(4472013,o6q10x38),(5545264,o6q10x39),(5781200,o6q10x40),(6275577,o6q10x41),(6534330,o6q10x42),(8258831,o6q10x43),(10304056,o6q10x44),(11063491,o6q10x45),(11458577,o6q10x46),(12280398,o6q10x47),(13595036,o6q10x48),(14055844,o6q10x49),(16538025,o6q10x50),(18176960,o6q10x51),(19934794,o6q10x52),(21817143,o6q10x53),(22473252,o6q10x54),(24530581,o6q10x55),(25978498,o6q10x56),(26726033,o6q10x57),(30708545,o6q10x58),(37011975,o6q10x59),(38978966,o6q10x60),(39991354,o6q10x61),(42075163,o6q10x62),(50015053,o6q10x63),(53741324,o6q10x64),(60409697,o6q10x65),(61814515,o6q10x66),(64697512,o6q10x67),(69209634,o6q10x68),(75588028,o6q10x69),(80653661,o6q10x70),(85969737,o6q10x71),(89656928,o6q10x72),(95408521,o6q10x73),(103502487,o6q10x74),(107737340,o6q10x75),(116595554,o6q10x76),(128423603,o6q10x77),(130893217,o6q10x78),(143779788,o6q10x79),(146467188,o6q10x80),(154755766,o6q10x81),(160473625,o6q10x82),(169345680,o6q10x83),(181741270,o6q10x84),(188188231,o6q10x85),(191475284,o6q10x86),(198178383,o6q10x87),(219346552,o6q10x88),(234371394,o6q10x89),(242166869,o6q10x90),(258339575,o6q10x91),(266723142,o6q10x92),(279679019,o6q10x93),(307000902,o6q10x94),(311742141,o6q10x95),(356925699,o6q10x96),(373025107,o6q10x97),(401060175,o6q10x98),(418622279,o6q10x99),(436754938,o6q10x100),(442928057,o6q10x101),(461840496,o6q10x102),(494699149,o6q10x103),(515237580,o6q10x104),(536408990,o6q10x105),(543609010,o6q10x106),(565644440,o6q10x107),(588343089,o6q10x108),(603850478,o6q10x109),(611718133,o6q10x110),(660550758,o6q10x111),(703429984,o6q10x112),(712250315,o6q10x113),(730139562,o6q10x114),(757602647,o6q10x115),(785833279,o6q10x116),(795416501,o6q10x117),(854769496,o6q10x118),(875272801,o6q10x119),(906716613,o6q10x120),(949950439,o6q10x121),(1006145595,o6q10x122),(1052867449,o6q10x123),(1113536148,o6q10x124),(1163928766,o6q10x125),(1202831123,o6q10x126),(1242700611,o6q10x127),(1269825410,o6q10x128),(1325404700,o6q10x129),(1368271485,o6q10x130),(1397421386,o6q10x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q10x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q10x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q10x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q10x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q10x4 : List Note := unpackNotes 44 582 72 72 584 582 0xb4067ea4d008008bc0400400400427c0c508281802002002002399b5771001780c000a06000000001c852002f00006000503000000111d591574100424241004369417d
private def o71q10x5 : List Note := unpackNotes 44 583 73 73 584 582 0x52035fb2b1008008008bc040040040040040042bc2c4030047356935680005e00000300280c00001c88e710000bc00280c00000180001d124520164a01a501a33f90ced
private def o71q10x6 : List Note := unpackNotes 44 584 74 75 584 582 0x5202e0f8d21578588030045e0200200200200200200200200239ab2a6b480005e00000000000c0e420cad0000bc0000001403000003a1200c710901612048014031a635743db9
private def o71q10x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb48000000000000001401800903f15a12004812018cca8a5ed
private def o71q10x8 : List Note := unpackNotes 44 585 76 77 584 582 0x29014adcb2844020020022f010af0b100180200200200200200239ab245a5280000c05e00000a0060000000390d9ce440000a00605e00180000000000a8c83ec5a43200480900864a229b11
private def o71q10x9 : List Note := unpackNotes 44 585 76 77 584 582 0x5202e1fe251a8040040045e0200200200200215e162003004004735694f9690000bc00000c00000007223da5280005e00000a0060000300000210c7ce44592800c4a0048092457e2256b39
private def o71q10x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c03210cc94a048092c04a001894d15b294c836d
private def o71q10x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff7148000000000000005001800060011ee96902404804a0018942b01d55c3a1
private def o71q10x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a0018000000000000003000db738a409012012800312856f4aa88bd5
private def o71q10x13 : List Note := unpackNotes 44 586 78 80 584 582 0x16809e53f9620e8040045f5e00062c4001400300400400400400400400400473564ee73c4800bc00005000c0000000000003390c23b0ea0000c05e0000280060000000000743442cd121034b0048048092d8d1d89a621
private def o71q10x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa789001780000600000000004464600cc38832004804804382aace2649
private def o71q10x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000002109c5d3c48b25000309400900924561ba32fe671
private def o71q10x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e00000000280030000000060190f10de5a81201258094000c253456cb23cdf6a5
private def o71q10x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006002275a2ae8120120128000c250aedc66c0b6d9
private def o71q10x18 : List Note := unpackNotes 44 586 80 82 584 579 0x986178622148040042bc2c4000500030040040040040040040040042ac8e278e3d00000000500030000000001800001fc7dfd240000a00060000000000000001800647b64ed024024025000184a158d347d6170d
private def o71q10x19 : List Note := unpackNotes 44 586 81 82 584 579 0x4eda776d6852010010af0b100014000600800800800800800800800855985fec31500000000500018000000000c000011c268e3d00000000500018000000000003000fdae7f4902400050001812012800060942b5ecad69b741
private def o71q10x20 : List Note := unpackNotes 44 586 81 82 584 582 0x1480a745f3a390640200215e2fb10000c010010010010010010010011cd59db36edb10000bc00028000c0000000001c8c2eb618a800000602f0000a00030000000000422246e7a38f4112c00028000c0900901253bc42f66c789
private def o71q10x21 : List Note := unpackNotes 44 586 82 83 584 582 0xb404dda9b76ba068040045e0200200200215e0000c58800050000c010010010011cd593a234e8f4005e0000600001400030000000000721db0e76d8800bc00000a000180000600000000044746151986220e801201200eca5a999fa7b1
private def o71q10x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c000000000300003a1da7e76d88059280003094068cdebbdcabe7e1
private def o71q10x23 : List Note := unpackNotes 44 587 83 83 584 579 0x28ce8d19d483157858800050000600800800800800800800800800800030021568242d04928000000000001800000000a0000c00dd9b9bb61000000000000028000300000c0000139cb2747a00940000c128033cc6e60c52c15
private def o71q10x24 : List Note := unpackNotes 44 587 83 84 584 582 0xa404a41ad483a82157858800018022f010010010010010010010010011cd5919cba33ad00000050000605e000000000000060391047da09250000bc00000000000014000180e848dd799bb6101202c24012034c621fd6a96cc61
private def o71q10x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad0000005000060000000000000124116e8249404801200900c663e17871ac95
private def o71q10x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e0000300000000000088a9199d919d48150024012012d5b76c8baccbd
private def o71q10x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000a92948039483a825002401200aecd0ada580ce1
private def o71q10x28 : List Note := unpackNotes 44 587 84 85 584 579 0x4b85a6b85ba0080080080080080080080080080000c0080085780a2d6ea2da200000000006000000000a0000600000cc19ccc24400000000000a0000600000600000004a2c27f2c2ed04a00480240158663eeedbad15
private def o71q10x29 : List Note := unpackNotes 44 587 85 85 584 582 0x16809b90acdc8620b4020022f010010010010010010010010010af000019c8b85865c2dd00178000000000030000039145a9ca2da2002f00000000000050000180000180032123301f198488090164a0000182501a2b4edc584f30d49
private def o71q10x30 : List Note := unpackNotes 44 587 85 85 584 582 0xb404e9aee74d81042010af0000197d880001400006008008008008008008008008008e6acdc83e6e43500178000000000000006039170accb85ba002f00000000000032125166328b688090161200901a6390ab99e774d99
private def o71q10x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e000018000000000004454b84de5c2dd02a004802400dcb2ce8068232432adc72dcdb5
private def o71q10x32 : List Note := unpackNotes 45 587 85 85 584 579 0x1515c7a8ae640a804004004004004000060040042cc2d40000a000030040040042bd348969a4650000030000000000280000c0000000074d5b3a6c28000000030000000000002a6e3c73721a8150024012006e596740343a89b69f544ade9
private def o71q10x33 : List Note := unpackNotes 45 587 86 85 584 579 0x15f15997c57a054020020020020020000300200216616a0000500000c010010010af515c194573a00000600000000000000a00001800009a43b2691940000000300000000a00001800000000a9d344c74d8102a004802400dcb2ce806875b33e32c664e1d
private def o71q10x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c00021093f06a49a46501278cb2cb3600001819002401202544af8808c89d6ab66d24e4d
private def o71q10x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c00210928acaca2b9d01202895f113093cc14c02432cb2cd800006064088ee6283bb3f54e81
private def o71q10x36 : List Note := unpackNotes 46 587 87 86 584 582 0x5a028c2ef9185e9042010b700000cbee400005000006008008008008008008008008008e6ccf37231e6e72002f000000000000000600000280000372373c4c6e79e800bc000000000000a00000c00021092f894c5f160809026120090144af88093cc14c024d2d8423460551eec5
private def o71q10x37 : List Note := unpackNotes 46 587 87 86 584 582 0x5202a0aa994155d02201001001178085b85c80000180200200200200200239b346174c8c2f6800000060000028000035e00000000001c8f370f1e6e72000178000030000000000000028000032a326e7678dcf3d0320048024000014000018a257c4049e60a60121da4edb66467eee9
private def o71q10x38 : List Note := unpackNotes 47 587 87 87 584 581 0x129fdf653fc1408804004004004004004000018010010b70b900000a00000c010010b3282a8e50558400000018000000000a00000c0000000046170c8c2f6800000002800003000000c0000000000e8ab878d51e6e72056e8f5f3e001200900a257c4048f304f0000060243ac1ace6d2e1af1d
private def o71q10x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c0000004a2e20ea4617b4091e60a6012b8aae4a050000060548f5f3e001200901a43528a774c9b4f51
private def o71q10x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c0000030128a0a7794156102401205ca257c4048f304f0000060242ab928040548f5f3e2243790517d8ca8f85
private def o71q10x41 : List Note := unpackNotes 48 587 88 87 584 582 0x29013aed763aed8a064020021762fbd00000180200200200200200200200239b73648f63649220001780000000000723411a63411fa0000000c05e0000000000002800001800a435958828a7f8480d23d7cf8b83ac561322ec5612e00512be20247982780000180934a671e86c79756fc1
private def o71q10x42 : List Note := unpackNotes 50 587 88 87 584 582 0x2d013d5b763d5b8a034020022f010010010010bf0000063040000280000180200200200239bb3aed5e3aed92002f000003000000a0000060000000000e46c919c6c9244005e000000018000000002d00a2ef1a08fd14944147c452038180891ebe7c018ac26431584b80000050000030a257c42516cbc4049418444d216d8fed
private def o71q10x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a0000060000000000180002d1b241f1b249100512be2116cbc48d538d0c292882811480e0601123d7cf8031584c8a969b5e55be36a9821
private def o71q10x44 : List Note := unpackNotes 50 588 88 87 584 582 0x5202c1829cc182c40858e1920000030045e0200200200200200200200200239c34d8cce4d8cfa00017800000000000000c0e47ab67c7ab7240002f00000000005000003000005a54728a3aed9223d7cf8031584c91b15849800001802895f108b65e21538d0c2928828a9ca79469d95b39861
private def o71q10x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e00000600000000000000280000180888a902451eadc901123d7cf8031584c862b097000000a000006144af8845b2f10a9c686149441416be0f1df6d1fd889
private def o71q10x46 : List Note := unpackNotes 51 588 89 88 584 582 0x135cc4b1ae62a80a80400400400400400000c00800863864800002800000c010010010c333f16319f8be8000003000000000005000001800000000c1822c60c16a0000000a0000030000006000000000002d098a628913633e804ce12d2f1ee00911ebe7c00c561320c5612e002895f1045b2f1054e33f000001852510505aaa5b5b157fc18bd
private def o71q10x47 : List Note := unpackNotes 51 588 89 88 584 579 0x4e6a03c73503202a0100100100100100000300200219619a00000a00000300400400431cd730fc6b98b2000000c000000000000002800000c000033f15319f8be800000000c0000000050000018000000004c064288c182d402412d2f1e600000300911ebe7c00c561320c5612e002895f1045b2f1054e3430525105062d01e9b3c46398f1
private def o71q10x48 : List Note := unpackNotes 51 588 89 87 584 579 0xbfd4271fea1880a804004004004004000018010010cb0cd00000a00000300400400431dcd4018e6a0740000030000000000000014000006000035cc2f1ae62c8000000018000000000002800000c000013f4de2467e2fa01209d2f1ee00923d7cf8031584e800000c62b097002895f108b65e21538d0c292882831ef059b6ca6e9925
private def o71q10x49 : List Note := unpackNotes 52 588 89 88 584 582 0x2d0141fe0320ff068048040045e02002002002002196000006334000014000006008008008e71cff506c7fa86a002f0000000c0000000000140000060001c8e69fcc73503a002f00000000030000000014000006000188e1f3e46b98b21538d0c14944141f3e974ac6f10ce025a5e3dc01223d7cf8018ac27400000618ac25c00512be22263916023a09861959
private def o71q10x50 : List Note := unpackNotes 52 588 89 88 584 582 0xb40536959c9b4ada0620100117808008008008008008008008678000018d1000005000001b9cb41fdf720ff08800bc00000000006000000050000018000723fd40b1fea1a800bc000000000000060001a8e69eac73503a00512be25645b2f1054e343052510507cfa5d0378867012d2f1e600000300911ebe7c00c56132226b4cdd0bd664b598d
private def o71q10x51 : List Note := unpackNotes 52 588 90 87 584 582 0x5203555d1c5557510216786880000030045e0200200200200200200200200239cb9b4ab626d2b880005e00000000000000c0000028000006e507f79c41fe110000bc00000000000a00000180006a0fb7b21fea1a88f5f3e00c5613256c5612e00512be2116cbc42a71a18525109000000c7cfa5d06f10ce2a73ce96f6100ccd9c5
private def o71q10x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000037214dc80883fc220f9f4ba03788672b0934bc7b802423d7cf800c56132062b097000000280000060512be2045b2f102a71a1889aca4b2764fe0fd9f5
private def o71q10x53 : List Note := unpackNotes 54 588 90 89 584 582 0x2d0133373f8ccdd12008008bc0400400400400400433c00000634400000a00000180200239cb2ecc018bb303a002f000000003000000280000060000000391555cac555755000000028000006bc000000000030000001a84a1e1e26d2b8822d97881538d0cac52510503e7d2e80de219ca494a28d233f86e0c08f5f3e0031584c818ac25c000000a0000019121a85100883fc2204a08a85982d64fe0f9a05
private def o71q10x54 : List Note := unpackNotes 55 588 90 89 584 582 0x14809a60c5c69831d029008008008bc0400400400400400400400435c723337398ccdd120001780000000000030000002800000600391765fcc5d981d0000bc00000001400000300000000000301c8aaadc62aabaa831584c818ac24c00000302f0a257c408b65e2054e343029288281f3e97406f10ce094a28d07f0dc1811ebe7c656e918913695c41988a65b8c000003031048f7971691df09a29
private def o71q10x55 : List Note := unpackNotes 55 588 90 88 584 582 0x1680b995eb8e657c203a0100117ed8000018dd000005000000c010010010010010010010011cebb4c1858d30642002f00000000000000000ce4ccdcb63337448000003017800000000000002800000600397419ba8bb303a3f86e0c11ebe7cbc062b099062b0970000005000000c144af8822d97882a71a1829288283e7d2e81bc4338a86c610168aaaea201a18a65b9424c4e75546df8475a81
private def o71q10x56 : List Note := unpackNotes 59 588 90 88 584 580 0x5e7e07c79f82901d008008008000018010010db0dd000005000000c010010010010010d7732bcf1ccaf940000000005000000c00000000000000306982f31a60c84000001800000000000000df5d09199ba247f0dc1823d7cf8018ac26418ac25c00512be208b65e20a9c6860a4a21200000187cfa5d03788673427e382945d981d00973a80a1814cb728095702a9004884f87cc00000308c849f338064434924f8734dbc5a91
private def o71q10x57 : List Note := unpackNotes 60 588 90 89 584 582 0x52027d7a9b1f5ea94034020020022f010010eb0ed0000006008008008008008e79cf3f0263cfc1680000000065e0000000005000000c000000e4732bbb1ccaf940002f0000014000003000000300000000072280e898d306420a4a20a07cfa5d01bc43397929451a0fe1b83023d7cf800c56132062b097000a257c408b65e25a1b58ea41199ba2403430de219c4c2423102a0090ea028602996e50125702a9004813e1f3000000c4928ece0179273ddacd
private def o71q10x58 : List Note := unpackNotes 60 588 90 89 584 582 0x2d014816a39205a9a06a010011780800800800800800800877800000c78800001400000300473d67d7a8f1f5eaa4005e000000000300000028000006000000723cfc018f3f05a002f000000000014000003000000300000391ccadcc732be502895f1022d978978a9c6860525109000000c1f3e97406f10ce094a28d07f0dc1811ebe7c0062b099031584b94b2ba91234c190971517250080541bc43380908c40a80243a80a180a65b940495c0aa40124909445367f8e261af9
private def o71q10x59 : List Note := unpackNotes 61 588 91 89 584 581 0x77ab7161c56e2c681abc400000a000000c010010010010010010010010010000018010010eb48169b8902d5100000000000018000000000014000001801f5e9fc3ebd5480000000000000a000000c000000c000000f3ef761e7e0b40a257c408b65e2054e343029288281f3e97406f10ce094a29100000061fc3706047af9f0018ac2640c5612e18c2bc50e657cae91f93c25c44c2ffb6000000c0441bc43380908c40a80243a80a180a65b940495c0aa4012214aaba2c626581b2d
private def o71q10x60 : List Note := unpackNotes 64 588 91 89 584 581 0x3cd6e03662dc06e40d5ea000005000000600800800800800800800800800800000c00800877ab715dc56e2c880000028000003000000000003000000001205a4e240b54400000000000000180000000050000006007d7a370faf5520512be2045b2f102a71a1814944140f9f4ba037886704a514880000030fe1b83023d7cf800c56132062b0970c2afbe879f82d08fc9e13a1a5b9a59006dcbd1a3701bc433952d759440000019e52271b81d4050c0532dca250d0539065b01478256c968ecd59161b61
private def o71q10x61 : List Note := unpackNotes 66 588 91 89 585 582 0x7faef0a0c5de14481aa0200000500000060040020010008004002001000800400000600200107dadc068c5b80de800000280000030000000000030000000015b8ace2b716440000014000001800000000000006000000902cdf1205aa20512be2045b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e0031584e8000003062b0970c0ee8087d7aa908fc9e1291f3e9740401494f230805acc17a346e037886705aeb2880000030a44e3703a80a180a65b9421a0a720b6028f0318d7bbed4f8989b95
private def o71q10x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f40000014000001800000000000006000000adc51f15b8b220512bea000000c116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7cf800c56132062b0970b7952c8902d5108fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e0750143014cb72843414f400000185b014780cd737c643ebd5480c90de219c21d1ed8a2d4f8985bad
private def o71q10x63 : List Note := unpackNotes 71 588 91 89 585 582 0x2d87bab48ec756920814a2200000500000060045e01000800400200100080040020010008e616c58b0b18b1642000000a000000c0bc0000000000000c0001c97784c62ef0a340000014000001817800000000000000060392dc052c5b80de831584e8000003062b0972f00512be2045b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e728738b48adc59110d053d000000616c051e5e09f0fb823f27840f9f4ba001494f0100b5982f468dc06f10ce0b5d64d052271b81d4050c65fff52d1205aa2042a2e4a0100a8e0d31bc9780341bc43380690c82d4000001806820d33f416dcd042dbc9
private def o71q10x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c590800000280000030000000000000000018017784362ef0a3418ac274000001831584b800512be2045b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e105353d16e037a21a0a7a000000c2d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e07501430f12e768adc59102a2e4a05000000602b1152dc040809d4122cbd1a3701bc433892d75934080497520c7501430196a05e8e5d3179bfd
private def o71q10x65 : List Note := unpackNotes 78 588 91 89 585 582 0x2d00c6e7f1c8dcfe880e80200117cac00000625a000005000000600400200100080040020010008e64efc50df1f8a1ea002f0000000a000000c0000000000000019c9d5a42e3ab491400000018178000000000003920101c462c59087f0dbf8000003047af9f2f00c56132062b097000a257c408b65e2054e343029288281f3e97406f10ce729f82368bbc28d0a44e3300000060ea02865e14cb72843414e416c051e013e1f7047e4f081f3e974002929e02016b305e8d1b80de219ca5bec64916e037a004975a000000c1d4050c7c2996e52504b8790240120827c3ee02100b598f8ff42b6054b701002750482f468dc06f10ce2229c28362f0af705c31
private def o71q10x66 : List Note := unpackNotes 82 588 91 89 585 582 0xa403223843244709a01a0080040022f00800426e139000000300200100080040023999c6e7eec8dcfea80000000065e00000280000030000000000727e28658fc50f50000bc00000500000060000006000000000e4d16c371d5a48a0a4a212000000c1f3e97406f10ce5e4a514683f86e0c08f5f3e0031584c818ac25c002895f1022d9789cbadfd2a3162c840805abc00000185e8d1b80de219cbcb5d64d052271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d3537794845de146802750680000030bd1a3701bc4339596bac9a0024ba903a80a180a65b94951c09491f0e894fc027c3ee02016b303fd0ad8a8369821622dc06e403410de219c04420b984b012822625e2f0af705c31
private def o71q10x67 : List Note := unpackNotes 84 588 91 89 585 582 0x168065f82ce4bf05b40d4010008bc0200100080040020010a38524000000c008e68722383724470a200017800000000018000001ca373f5646e7f540002f00000140000018000000000018000393f1420c7e287a800a257c408b65e25e2a719f8000003052510503e7d2e80de219c129451a0fe1b83023d7cf800c561327262db628ead245013e1f3000000611f93c207cfa5d2f005253c0402d660bd1a3701bc43382d759341489c6e0750143014cb72843414e4e575df4918b1642027c3e6000000c0805acc0ff42b65e2a5b808013a82417a346e037886705aeb2680092ea40ea028602996e508e04a4908352c228a2ef0a2403431fe856c0a96e02160908cb2780241bc4338496bac9a022101ce72fc1f8bdc75
private def o71q10x68 : List Note := unpackNotes 86 588 92 89 585 581 0xa7d13c28c513c2a40d55100000280000019a010034010008004002001000800000c00426972fc15712fc171009000000000000300000000005000000300911c138911c2880000000000000a000000600000003000011b9f6311b9fd500144af88116cbc40a9c67e00000060a4a20a0c087e501cd1a880805acc1fc3706047af9f0018ac264168702a1f8a1ea027c3ee08fc9e10684a2881538cfc000000c0805acc17a346e037886705aeb26829138dc0ea028602996e5086829c854260943ab491404f87cc000000c0805acc0ff42b6054b701002750482f468dc06f10ce0b5d64d00125d481d4050c0532dca11c09493a7e2ff4862c590ae09380b9b800000180487fa15b02a5b80912ae0fa4597a346e037886705aeb26804860af1401210a65b9408402d66043a6b1f1187dbb45c99
private def o71q10x69 : List Note := unpackNotes 84 588 92 90 585 583 0x21abac5c5ee2c5c60204aac8000000c7c020068d00802a00800439a9a89e12e289e15a012000000a00000064e0034000000000000601e92fc14712fc1710090017800000000000000a00000060391b5108624470a2047af9f000c561322f0c5612e000a257c4045b2f5000000302a71a180a4a20a0bca9da80fe50fe0100b598e42ce4cf88dcfea81d4050c02996e5043414e45e2d80a2c000000c027c3ee047e4f081a128a202a71a180402d6605e8d1b806f10ce05aeb268e462f63687e287a81d4050c02996e5047025245e0e894ec000000c027c3ee0100b5980ff42b602a5b808009d41205e8d1b806f10ce05aeb2690504732e875692285875013f0000003014cb7280402d66270193c1a2d101168a271e144fe03fd0ad80a96e02055c1f4817a346e01bc433816bac9a1106a38252218b163a02204064f068041a248f5b803408544a910587dbb45cad
private def o71q10x70 : List Note := unpackNotes 78 588 92 89 585 582 0x107d3c00000600dd562e2eb162e301025000000a00000067c0069a005400e544f083144f0ad009000000a00000069c000003006800000000f43620d512fc1710090402d665e7f0dc1811ebe7c0062b099031584b800512be2045b2f102a719f800000182928829c93f657224470a206f10ce0b5d64d2f29138dc0ea028602996e5086829c82d80a2c000000c04f87dc11f93c20d0945102a71a180805acce418c85311b9fd5037886705aeb26978049752075013f000000302996e508e04a480e894fc027c3ee02016b303fd0ad8152dc04009d4127256903687e287a81bc43382d75934bc8d2d0903a809f8000001814cb7280805acc0193c1a0808b45078513f81fe856c0a96e020ab83e91d52601f43ab4914086f10c6000000604225930a5008965994d18032783424123682a5004863fd0ad8152dc04042aaafa699434661cd1
private def o71q10x71 : List Note := unpackNotes 70 588 92 90 582 582 0x78000003006ea58b8b5c58b8c040940000014000000cf800d34000001805400e46b53ad8a2785680482a719f8000001a7298f87200d02016b303f86e0c047af9f000c56132031584b80f517fa34897e0b880482a71a180402d665e2f468dc037886702d759340a44e3701d4050c02996e5043414e40b6028b0000003009f0fb9c9af1df5122385103fd0ad80a96e020027504978bd1a3700de219c0b5d64d00092eb4000000c0ea0286014cb72832fcd3205b01478027c3ee72210ecc446e7f540ff42b602a5b80815707d25e2f468cc000000c06f10ce05aeb26811a5a1203a80a180532dca0100b5980193c1a04045a29487998250fc50f503fd0ad80a96e02090a03e8f8a7f567000000301bc4338e8b5d64d010402d66021e020f45c5a4b97816653460064f06888c0213101949f4045a2e18a1d01
private def o71q10x72 : List Note := unpackNotes 63 588 92 90 581 582 0xf001ba962e293162e301025000000500000033e065967401a682e4a0100a823d7cf80e467247a8a27856804809f0f98000001a7216f5da00d02016b302f468dc037886702d759340a44e3701d4050c02996e53d4315c6225f82e2012027c3ee5e0805acc07fa15b0152dc04004ea0902f468dc037886702d759340024ba901d404fc000000c0532dca726bc77d4488e1440193c1a04045a2978f0a27f01fe856c054b70102ae0fa40bd1a33000000301bc433816bac9a046968480ea0286014cb729c8843b3111b9fd50064f06818042625e2267a2c07fa157000000302a5b80824280fa053fab5806f10ce05aeb2680402d6603c041e81692e5e222dc44043f143d4080c9e0d016883855a000000601a0854b7010188661d860110413751d80b46145f1a2e18a1d09
private def o71q10x73 : List Note := unpackNotes 54 588 92 25 581 581 0x32cb3801b112de20058b8c0409404f87c8000001842debb0036a40cc4f80541d405080532dc82037ef4289e15a012027c3e4000000cd33a111001a3c63f1c0bd1a3601bc43302d7593000497500750142014cb7212cd474b097e0b88048832f8303c289f80ff42b4054b700055c1f402f468d806f10cc0b5d64c046968401d404f800000180a65b900fb4568488e1440193c180c02130044cf4501fe85680a96e00121407c053fab3000000301bc43302d7593023d754807501420832f83025f08808dcfea8032783151804260080142d43c3fd0ab000000302a5b80110cc3b0804409ba8e80f01078080dfd4e07a5d6de4b2a6991d35
private def o71q10x74 : List Note := unpackNotes 51 588 92 26 584 582 0x675eca768b7278d29025014cb720f04320b000dd425bc400b1718081280a65ba00000019f0ce021000d3440cc4f805406f10cc05aeb2639139c6b0289e15a01202996e800000069c57e3eb00343c63f1c03fd0ad00a96e00090a03e0265ad9401bc433016bac98f49ad93a097e0b880484197c19785994d100193c18060109801133d1403fd0ad00a96e00090a03e014fead401bc431000000302d75931683ed15a122385101e020f000dfd4e4616653440064f0601804260000a16a00ff42ac000000c054b7002a24280f8040599f38081bc4330f1065f0622248031046e7f54083c041e010906c8b2401208064f0800000030212086a0f005410d0923d6c01a083eb176b2a6991d35
private def o71q10x75 : List Note := unpackNotes 44 588 92 26 581 582 0x65332676b93c69481280de219878219058006ea1f0209858b8c0409406f10c4000000cf86701080069a0b3f1fc02a07fa15a0152dc01c8cd72fe144f0ad00901bc43100000034e2bf1f5801a1065f0602cca68800c9e0c030084c00899e8a01fe8568054b7007a59908684bf05c402406f10cc0832f832f026ea3a01e020f000dfd4e02cca68800c9e0c030084c000142d401fe855800000180a96e00945698cf0911c28890447ff4021487af00c4c770889813751d00f01078541f39040785994cf000000300327830686010980148132f14009040302d280f4366dd4c460961d69
private def o71q10x76 : List Note := unpackNotes 39 588 92 26 581 582 0x194cc99dae4f1a5204a054b7001e0923d6c01ba87c0826162e30102502a5b8200000033e083855001a682cfc7f00a803278300c021307214678c8513c2b40240a96e08000000d3869a82200684197c18026ea3a01e020f0118987c0766fdb800c9e0c030084c1c8ea6d4e12fc17100900605a52b0a59cba0111ffd00d07f88057878c8026ea3a01e020f0118987c053b783800c9e10000000606010980d15a633c24470a205203bb0a802410a59cba02088ffe805200af5280241026ea360000006041e020f00c41e3b84c460961d79
private def o71q10x77 : List Note := unpackNotes 34 588 92 26 581 582 0x65212039b93c6948128032783078248f5b006ea280528058b8c040940193c20000000cf820e1540069a043507802a026ea3a01e020f1c875aaac144f0ad0090064f0800000034e1a6a08801a00c0b4a029672e80447ff40341fe2015e1e32009ba8e8078083c62439e7204bf05c4024100c9e0c0201816946c0e8ca28e84e7ba0170abe36a029672e80447ff4221a0ff102c34cf348026ea36000000603c041e112cbf708488e14405414829a782000000601a0a41c6f04c460961d7d
private def o71q10x78 : List Note := unpackNotes 30 588 92 26 580 581 0x48480e6e4f1a5204a00c9e0c01070aa00362280528058b8c040940193c20000000c0d3504400da87d635f00a809ba8e8078083c081f1150a27856804803278400000019a1e591c001a147f2e2029672e80447ff40341fe200d33cd2009ba8e8078083c374c9527812fc171011381d194512139ee80081081050614b39740223ffa021a0ff100820d79b0204dd46c000000c1078083c0742c6186d6841add9d
private def o71q10x79 : List Note := unpackNotes 27 588 92 26 580 582 0xca287c4f7278d29025013751d0f041c2a800dd45cec620b17180812809ba8d80000019f0d3504400d341222fd805414b39740223ffa3123b4c9c289e15a012026ea360000006243cb2380034101ad68c4e2ac56c401d19450139ee800108105014b39740223ffa1594155a584bf05c4054101e44c003211fb118024103a328a02139ee800641a8893000000300904111ffd0082c6186d6841add9d
private def o71q10x80 : List Note := unpackNotes 23 588 92 26 580 582 0x328a1f13dc9e34a4094088ffe83c0a69e180375173b1882c5c60204a0447ff800000067c19f9850034d0488bf601501d19450139ee80945ddac80a278568048111ffe0000001810ebd6001a080d6b461b0eac13200791300c8bae5ee131bdb82200e8ca2809cf7401ba622396097e0b88108203c898006407b766000000300d06418ec68d6841adda1
private def o71q10x81 : List Note := unpackNotes 19 588 92 25 581 582 0xcbd2461ee4f1a5204a07465143c14d3c3006ea7c99020b1718081281d194300000033e19f9850034d1cd6a6002a1d5826401e44c0427d87680a27856804860e8ca18000001821d7ac0034148bead00012089249e6023dc6570088e76fa163ab04c803c8980262f40d5ae980319dd1
private def o71q10x82 : List Note := unpackNotes 18 588 92 25 580 69 0x15e9230f7278d29025283a328a1433f30a006c4f93204162e301025283a3286000000628875eb000d8835aef801528eac132140f22600aa9c8f60a2785680481d194300000032435aef801509249e607b8cae000c5a801d5826401e44c00ab468ce980319dd1
private def o71q10x83 : List Note := unpackNotes 17 588 92 25 580 70 0x32f49187b93c6948128a0791300780f6ec800db4f93204162e301025140f226200000032e0bb9d90034506b5df002a289249e60a3dc65708975d7f0289e15a01203c8988000000c06b5df002a08d1568486e37d401212493cc0f7195c012a098e980319dd1
private def o71q10x84 : List Note := unpackNotes 14 588 92 25 581 70 0x196436eedc9e34a4094512493cc3c07b764006d2a8bcac0b171808128a24927880000019305dcec801ae95161e40154c7eb7150508d15684513334c144f0ad00909249e20000006446362800250468ab4012a098e980319dd1
private def o71q10x85 : List Note := unpackNotes 11 588 92 25 581 69 0x6590dbbb7278d2902528468ab43c64b2e9006f5517958162e30102528468ab8000000638a9ed3600d695161e4015024998e06f378202d6b6b0a27856804a21e7240e980315dfd
private def o71q10x86 : List Note := unpackNotes 10 588 92 25 580 69 0x1590dbbb7278d2902528468ab41454f69b006c5517958162e30102528468ab8000000607087e800d0177428015024998e06f378212794916fdcf3c1e05
private def o71q10x87 : List Note := unpackNotes 9 588 92 25 580 69 0x1590dbbb7278d2902528468ab4143843f4006c5517958162e3010250468ab800000064924f21c042049331c0de6f040794916fdcf3c1e05
private def o71q10x88 : List Note := unpackNotes 9 588 92 25 579 69 0xaab69332e4f1a5204a5049331c587087e800dab0e16f42c5c60204a0493314000000c11193d80421a9708c0734ac00794916fdcf3c1e05
private def o71q10x89 : List Note := unpackNotes 8 588 92 25 580 69 0x2aada4ccb93c6948129439a5601609d71980362c385bd0b17180812839a56200000030078d3101081e69fb1266fc4efdcf3c1e09
private def o71q10x90 : List Note := unpackNotes 7 588 92 25 580 69 0x1540ce8f5c9e34a4094a0f34fd8b04eb8cc01b177c6b5858b8c040940f34fc80000019232182e01280eecf2fdcf3c1e09
private def o71q10x91 : List Note := unpackNotes 5 64 92 25 580 68 0xa819d1eb93c69489283cd3f602917a35880cdc046ba0b1717e9300eecf2fdcf3c10e84
private def o71q10x92 : List Note := unpackNotes 4 588 93 25 580 68 0x25033a3d393c694812aa8c571c1060827006a71ef4cd13fd6bde55
private def o71q10x93 : List Note := unpackNotes 4 588 93 25 579 68 0xd2dfd624e4f1a5204a3eb9b6820c104e00d31ef4cd13fd6bde55
private def o71q10x94 : List Note := unpackNotes 4 588 93 25 579 67 0x52dfd624e4f1a5204a3eb9b68121aa8a00d2348f0913fd6bde55
private def o71q10x95 : List Note := unpackNotes 4 588 93 25 579 68 0xd066dca8e4f1a5204a0a4e898121aa8a00d2348f0913fd6bde55
private def o71q10x96 : List Note := unpackNotes 4 588 93 24 579 67 0x50cdb951c9e34a4094293a2606b0a250069e8f8c913fd6bde55
private def o71q10x97 : List Note := unpackNotes 4 588 93 23 579 67 0x519b72a393c6948128a4e8981c876b0034a0c6d113fd6bde55
private def o71q10x98 : List Note := unpackNotes 4 588 93 23 579 68 0xd6d8258393c6948128aa441c1c876b0034a0c6d113fd6bde55
private def o71q10x99 : List Note := unpackNotes 3 64 93 23 580 68 0x96d8258393c694892473ee7020a0c6d113fd6bd0eaa
private def o71q10x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00131c9e34a01a2831b444ff5af72a
private def o71q10x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb987278d2806811fee144ff5af72a
private def o71q10x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9744
private def o71q10x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
private def o71q10x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9744
def plan71q10 : List Round := [(10,o71q10x0),(61,o71q10x1),(119,o71q10x2),(348,o71q10x3),(543,o71q10x4),(1166,o71q10x5),(2947,o71q10x6),(3848,o71q10x7),(7809,o71q10x8),(11774,o71q10x9),(14245,o71q10x10),(20332,o71q10x11),(32877,o71q10x12),(50489,o71q10x13),(57691,o71q10x14),(83963,o71q10x15),(105882,o71q10x16),(118326,o71q10x17),(162292,o71q10x18),(197743,o71q10x19),(261426,o71q10x20),(368872,o71q10x21),(433585,o71q10x22),(468962,o71q10x23),(546165,o71q10x24),(588159,o71q10x25),(679364,o71q10x26),(1083936,o71q10x27),(1227083,o71q10x28),(1467814,o71q10x29),(1555421,o71q10x30),(2053685,o71q10x31),(2166190,o71q10x32),(2531555,o71q10x33),(2941299,o71q10x34),(3240818,o71q10x35),(3732271,o71q10x36),(4277607,o71q10x37),(4472013,o71q10x38),(5545264,o71q10x39),(5781200,o71q10x40),(6275577,o71q10x41),(6534330,o71q10x42),(8258831,o71q10x43),(10304056,o71q10x44),(11063491,o71q10x45),(11458577,o71q10x46),(12280398,o71q10x47),(13595036,o71q10x48),(14055844,o71q10x49),(16538025,o71q10x50),(18176960,o71q10x51),(19934794,o71q10x52),(21817143,o71q10x53),(22473252,o71q10x54),(24530581,o71q10x55),(25978498,o71q10x56),(26726033,o71q10x57),(30708545,o71q10x58),(37011975,o71q10x59),(38978966,o71q10x60),(39991354,o71q10x61),(42075163,o71q10x62),(50015053,o71q10x63),(53741324,o71q10x64),(60409697,o71q10x65),(61814515,o71q10x66),(64697512,o71q10x67),(69209634,o71q10x68),(75588028,o71q10x69),(80653661,o71q10x70),(85969737,o71q10x71),(89656928,o71q10x72),(95408521,o71q10x73),(103502487,o71q10x74),(107737340,o71q10x75),(116595554,o71q10x76),(128423603,o71q10x77),(130893217,o71q10x78),(143779788,o71q10x79),(146467188,o71q10x80),(154755766,o71q10x81),(160473625,o71q10x82),(169345680,o71q10x83),(181741270,o71q10x84),(188188231,o71q10x85),(191475284,o71q10x86),(198178383,o71q10x87),(219346552,o71q10x88),(234371394,o71q10x89),(242166869,o71q10x90),(258339575,o71q10x91),(266723142,o71q10x92),(279679019,o71q10x93),(307000902,o71q10x94),(311742141,o71q10x95),(356925699,o71q10x96),(373025107,o71q10x97),(401060175,o71q10x98),(418622279,o71q10x99),(436754938,o71q10x100),(442928057,o71q10x101),(461840496,o71q10x102),(494699149,o71q10x103),(515237580,o71q10x104),(536408990,o71q10x105),(543609010,o71q10x106),(565644440,o71q10x107),(588343089,o71q10x108),(603850478,o71q10x109),(611718133,o71q10x110),(660550758,o71q10x111),(703429984,o71q10x112),(712250315,o71q10x113),(730139562,o71q10x114),(757602647,o71q10x115),(785833279,o71q10x116),(795416501,o71q10x117),(854769496,o71q10x118),(875272801,o71q10x119),(906716613,o71q10x120),(949950439,o71q10x121),(1006145595,o71q10x122),(1052867449,o71q10x123),(1113536148,o71q10x124),(1163928766,o71q10x125),(1202831123,o71q10x126),(1242700611,o71q10x127),(1269825410,o71q10x128),(1325404700,o71q10x129),(1368271485,o71q10x130),(1397421386,o71q10x131)]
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
private def o6q11x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q11x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q11x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec0be8a185040a08141178239dc3649000143000000001830500108ba8281
private def o6q11x3 : List Note := unpackNotes 36 582 70 71 583 582 0x44fac18d6d0a180400801002004008e7393a49002f00000050c00000c88b248201818050c080200802008020080200802ca2ea08281
private def o6q11x4 : List Note := unpackNotes 42 582 71 72 584 582 0x21f010d34040d5008008e63d5f89209c063405060000000391492005e0000c000a0c00000c964c92080603005060401004010040100401004015085d410281
private def o6q11x5 : List Note := unpackNotes 44 582 72 73 584 582 0x44b4e93a9c40f834d00d5003911dc4904e0d00a06000000c0039124a49000178000180140c00000e92a32482008060180080200802008020080200ac20ba820281
private def o6q11x6 : List Note := unpackNotes 44 582 72 74 579 582 0x12883a9c40f834d00a06a801c8037124138340140c0000000603910a5248000bc0000060000074aa8c9208020180600200802008020080200802e14175040281
private def o6q11x7 : List Note := unpackNotes 44 582 72 75 579 581 0x540eea71001b500503540060007ae2481a0d002818000300000028a524800003000000140c00000d37519242010080281820100804020100804060061274175080281
private def o6q11x8 : List Note := unpackNotes 44 582 72 76 579 582 0x192953881f069a005035400019c83f5c4904e0d00140c0000c00000e46d252480000197800000281800001d2468c920802018060020080200802008020080295d05d4100281
private def o6q11x9 : List Note := unpackNotes 44 582 72 76 579 582 0x2505ed4e207c1a680140d500006723217124138340050300003000003923e94920002f000001800001d4a88c9208020180600200802008020080200802e2105d4100281
private def o6q11x10 : List Note := unpackNotes 44 582 72 77 579 582 0xc942e5a9c40f834d00140d5000603910d5c4904e0d000a060000000060392504a49002f0000001800140c00000c9c2a32482018006000503020080200802008020080200a2320ba8200281
private def o6q11x11 : List Note := unpackNotes 44 582 72 77 579 581 0x543f9a9c4006d400503540018011f2e2481a0d000a0600060000000702949200006000000005030000035109192420100800a0608040201008040201018006186d05d4200281
private def o6q11x12 : List Note := unpackNotes 44 582 72 78 579 581 0x2a22f6a71001b500d500036f5c490340018d0005030000000021f252480000000000a0600000698591924201008005030402010080402010080c00184f020ba8400281
private def o6q11x13 : List Note := unpackNotes 44 582 72 78 579 582 0x946c0d4e207c1a6806a801c90b571241380031a000a06000000039309a52480000cbc000000028180000194ee232482018003000140c080200802008020080200802f2a41750400281
private def o6q11x14 : List Note := unpackNotes 44 582 72 79 579 582 0x9441e6a7103e0d34035400e46015c4904e0d0060000000392761292400bc000003000005030000032793a324820180018000503020080200802008020080200a2a882ea0800281
private def o6q11x15 : List Note := unpackNotes 44 582 72 79 579 582 0x945f26a7103e0d34035400e49c65c4904e0d00028180000000c00393c8d29240005e0000018000503000003a8a8a32482008060180080200802008020080200b27282ea0800281
private def o6q11x16 : List Note := unpackNotes 44 582 72 79 579 582 0x2526dda9c40f834d0005035400e4f105c4904e0d00028180000000c00394535292400bc000000180005030000032c9b2324820180018000503020080200802008020080200bf9e82ea0800281
private def o6q11x17 : List Note := unpackNotes 44 582 72 80 579 581 0x547813538800da806a8002276b8920683400050300006000000064c9292400001800000000281800001a7f2d192420100800140c100804020100804020300018471a82ea1000281
private def o6q11x18 : List Note := unpackNotes 44 582 72 80 579 581 0xa912c6a71001b500d5000648171240d00018d000140c00000000fe3a52480000000000281800001a8e21192420100800140c100804020100804020300018618682ea1000281
private def o6q11x19 : List Note := unpackNotes 44 582 72 80 579 581 0x54c88b5388000031b5000281aa000fdaae2481a0d000140c000000011c2252480000000000281800001ac2f9192420100800140c10080402010080402030001876d482ea1000281
private def o6q11x20 : List Note := unpackNotes 44 582 72 81 579 582 0x947e9da9c40f8000634d000140d5003923735c4904e00018d0000a0600000003930bb4a490000001978000000140c00000e9db3232482008060180080200802008020080200a74620ba82000281
private def o6q11x21 : List Note := unpackNotes 44 582 72 81 579 582 0x948d91a9c40f834d00d5003930a95c4904e0d0000a0600006000000393b624a49002f000000018000140c00000ca744a3248201800060000503020080200802008020080200b76aa0ba82000281
private def o6q11x22 : List Note := unpackNotes 44 582 72 82 579 582 0x946134d4e207c1a68000503540000c0723b505c4904e0d0000503000000000180e49d0a94920002f000000180000a060000074dda48c92080201806002008020080200802008028247417504000281
private def o6q11x23 : List Note := unpackNotes 44 582 72 82 579 581 0x151da0b538800da8000503540000c009ce6b89206834000140c0000600000006ece4a490000000c00000000a06000006a090d19242010080005030402010080402010080c000184674a0ba84000281
private def o6q11x24 : List Note := unpackNotes 44 582 72 82 579 582 0xc949cc8d4e207c1a68000503540000c0726ebc5c4904e0d0000503000000c00000e50480949200000019780000000a06000007519ca8c9208020180600200802008020080200802a41b417504000281
private def o6q11x25 : List Note := unpackNotes 44 582 72 82 579 581 0x54dd5ad4e20036a01aa001045cb89206800031a0000a06000000008ce14a490000000c00000000a06000006a905d19242010080005030402010080402010080c00018585d20ba84000281
private def o6q11x26 : List Note := unpackNotes 44 582 72 82 579 582 0x95043ed4e207c1a6806a801ca333d712413834000140c0000600000039520a2524800000cbc000000002818000019585b23248201800030000140c080200802008020080200802cc21417504000281
private def o6q11x27 : List Note := unpackNotes 44 582 72 83 579 582 0x948cc06a7103e0d34000140d50000180e4a4025c4904e0d0000281800006000000392c2c929240005e000000180000503000003a660f232482008060180080200802008020080200a8b6482ea08000281
private def o6q11x28 : List Note := unpackNotes 44 582 72 83 579 581 0x54a3f36a71001b500d500058502e2481a0d00002818000060000000660d25248000000300000000140c00000d516b919242010080002818201008040201008040600006170b6417508000281
private def o6q11x29 : List Note := unpackNotes 44 582 72 83 579 582 0x94b0916a7103e0d34035400e4cc085c4904e0d000028180000600000039516ad29240000032f0000000005030000032b859232482018000180000503020080200802008020080200b721682ea08000281
private def o6q11x30 : List Note := unpackNotes 44 582 72 83 579 582 0x94cbf96a7103e0d34035400e545995c4904e0d0060000000395c2b9292400bc00000030000005030000032dc84232482018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q11x31 : List Note := unpackNotes 44 582 72 84 579 582 0x94a2c5353881f069a01aa00725c271712413834000050300000001800039372089492005e0000000c000000a060000064e9ada324820180000c0000140c0802008020080200802008029a45905d410000281
private def o6q11x32 : List Note := unpackNotes 44 582 72 84 579 581 0x152e11ad4e20036a01aa000dc792e2481a0d0060000000074d5d29240000018000000000281800001a9a4491924201008000140c1008040201008040203000018515ca82ea10000281
private def o6q11x33 : List Note := unpackNotes 44 582 72 84 579 581 0xa9b8e36a71001b500d500074d1571240d000018d0000140c0000000134872524800000000000281800001aa2b811924201008000140c10080402010080402030000185f15c82ea10000281
private def o6q11x34 : List Note := unpackNotes 44 582 72 84 579 582 0x94e99b353881f069a01aa00729a3f571241380000c680000a06000000039515ba9492000000cbc000000000a0600000657c552324820180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q11x35 : List Note := unpackNotes 44 582 72 84 579 582 0x254d1dcd4e207c1a6806a801ca8acb5c4904e0d0000140c000018000000e57c5325248000bc000000180000281800001d6e7928c9208020180600200802008020080200802f373105d410000281
private def o6q11x36 : List Note := unpackNotes 44 582 72 85 579 582 0x94a2af1a9c40f834d00d500392f8945c4904e0d00000a06000000000c0039373c54a49002f00000000180000140c00000c9e6e4a324820180000600000503020080200802008020080200a30bc20ba820000281
private def o6q11x37 : List Note := unpackNotes 44 582 72 85 579 582 0x94be215a9c40f834d0000140d50039373b25c4904e0d00000a06000000000060393cdc54a49000178000000180000140c00000ea30baa32482008060180080200802008020080200a82aaa0ba820000281
private def o6q11x38 : List Note := unpackNotes 44 582 72 85 579 581 0x54dce91a9c4006d400005035400001801e6d9ae2481a0d00000a0600000600000008c2e294920000000300000000050300000354154519242010080000a06080402010080402010180000614ff0105d420000281
private def o6q11x39 : List Note := unpackNotes 44 582 72 85 579 582 0x94f3691a9c40f834d00d500394615f5c4904e0d00000a06000006000000395054e4a4900000032f000000000140c00000ca9fde2324820180000600000503020080200802008020080200b411ea0ba820000281
private def o6q11x40 : List Note := unpackNotes 44 582 72 85 579 582 0x9518541a9c40f834d0000140d50000060395053c5c4904e0d00000a060000060000003953fb84a49000178000000180000140c00000eb411d232482008060180080200802008020080200b649120ba820000281
private def o6q11x41 : List Note := unpackNotes 44 582 72 85 579 582 0xc95414b5a9c40f834d0000140d500000603953fa65c4904e0d00000a0600000000006039682364a4900017800000c00000eb648fa32482008060180080200802008020080200baed7a0ba820000281
private def o6q11x42 : List Note := unpackNotes 44 582 72 85 579 582 0x954fe5da9c40f834d0000140d50039682235c4904e0d00000a06000000000060396c91b4a49002f00000000180000140c00000cbaed62324820180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q11x43 : List Note := unpackNotes 44 582 72 86 579 582 0x94d042ad4e20000063e0d340000281aa00726c9085c4904e0d000005030000000000180e4ebb5094920002f00000001800000a060000074f56d88c92080201806002008020080200802008029b19d4175040000281
private def o6q11x44 : List Note := unpackNotes 44 582 72 86 579 582 0x253647d35388000018f834d00000a06a801c9d76557124138340000140c000000000060393d5b425248000bc0000060000075363348c9208020180600200802008020080200802c182a4175040000281
private def o6q11x45 : List Note := unpackNotes 44 582 72 86 579 582 0x129d7619a9c40f834d00000a06a801c9ead557124138340000140c000000000060394d8cb25248017800000000600000281800001960c13a324820180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q11x46 : List Note := unpackNotes 44 582 72 86 579 581 0x153d5a3b538800da800005035400000c0136308b892068340000140c0000060000000c18234a49000000180000000000a06000006b3f161192420100800005030402010080402010080c0000186b98a20ba840000281
private def o6q11x47 : List Note := unpackNotes 44 582 72 86 579 581 0x2a9b1756a71001b500d5000c18115c49034000018d000005030000000067e2a25248000000000000a06000006b5cc3d192420100800005030402010080402010080c00001873502a0ba840000281
private def o6q11x48 : List Note := unpackNotes 44 582 72 86 579 581 0x5583004d4e200000031b500000a06a80067e212e2481a0d00000503000000006b985a5248000000000000a06000006b9a801192420100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q11x49 : List Note := unpackNotes 44 582 72 87 579 582 0x94cfc346a7103e00000634d000005035400e4d72fa5c4904e0000063400000a0600000003939a7f5292400000032f000000000050300000327fa83a3248201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q11x50 : List Note := unpackNotes 44 582 72 87 579 582 0x94d72eb6a7103e0d34035400e4e69eb5c4904e0d0060000000393fd40d292400bc000000030000000503000003283fbf23248201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q11x51 : List Note := unpackNotes 44 582 72 87 579 582 0x94e69dc6a7103e0d34035400e4ff4f15c4904e0d000002818000000000c003941fde929240005e00000001800000503000003a9b4aba32482008060180080200802008020080200aaaba482ea080000281
private def o6q11x52 : List Note := unpackNotes 44 582 72 87 579 582 0x253fd389a9c40f834d000005035400e507f675c4904e0d000002818000000000060394da54d29240005e000003000003aaaae7a32482008060180080200802008020080200aecc0882ea080000281
private def o6q11x53 : List Note := unpackNotes 44 582 72 87 579 582 0x2541fd61a9c40f834d000005035400e5369405c4904e0d0000028180000000000603955572d292400bc0000000018000005030000032bb300a3248201800001800000503020080200802008020080200b3374082ea080000281
private def o6q11x54 : List Note := unpackNotes 44 582 72 87 579 582 0x95369326a710000018f834d000005035400e5555b85c4904e0d000002818000000000060395d97f529240005e00000001800000503000003accdcea32482008060180080200802008020080200b4c18c82ea080000281
private def o6q11x55 : List Note := unpackNotes 44 582 72 87 579 582 0x255556a5a9c40f834d000005035400e5765ea5c4904e0d000002818000000000c0039666e65292400bc0000000018000005030000032d3061a3248201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q11x56 : List Note := unpackNotes 44 582 72 87 579 581 0x55765dc6a71001b500d5000ccdc3ae2481a0d0000028180000060000000d305fa524800000060000000000140c00000d732bc919242010080000281820100804020100804060000061e7e094175080000281
private def o6q11x57 : List Note := unpackNotes 44 582 72 87 579 582 0x9599b786a7103e0d340000140d500000180e5a60ad5c4904e0d00000281800000600000039732bbd29240000000197800000000503000003af3f02a32482008060180080200802008020080200bebd4e82ea080000281
private def o6q11x58 : List Note := unpackNotes 45 582 90 90 584 582 0x7d6cb0283b2c0a0d9bad3bdd23472c0a62ca07c1a68000001aa00721ccadd40000712413834000001400000300000018000000e43cfc02800005248017800000000060000002800000600000643ebd488000032482018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q11x59 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9b13c9d1c72c0a62ca0036a0000006a8000f3ef7a000038920683400000140000030000001800000007d7a8100000a4900000001800000000000a000001800001a240b4e400001924201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q11x60 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd89de1c9b96053165001b50000003540007d7a3900001c490340000018d0000005000000c000000004816948000052480000000000000a000001800001a2b715d400001924201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q11x61 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9b13b5343f2c0a62ca000000031b5000000a000001aa00048167080000e2481a0d0000005000000c0000000056e2b28000052480000000000000a000001800001a2dc068400001924201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q11x62 : List Note := unpackNotes 45 582 90 90 579 581 0x2581419960506cd89c7e77396053165001b5000000a000001aa00056e28e80000e2481a0d0000005000000c000000005b80c88000052480000000000000a000001800001a2ef09c400001924201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q11x63 : List Note := unpackNotes 45 582 90 90 579 582 0x7a581419960506cdd4d52799cb0298b281f000000634d000000a000001aa00722dc0534000071241380000031a000000a00000180000000e45de1328000052480000000cbc000000000028000006000006462c5848000032482018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q11x64 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366c4d08983cb0298b280000000c6d40000028000006a800177843a000038920680000031a000000a000001800000000c58af900000a4900000001800000000000a000001800001a3ab48a400001924201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q11x65 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd4ce291dcb0298b281f069a0000006a801c8c58ab100001c4904e0d000000180000000e475690e8000052480000000cbc00000000002800000600000647e286e80000324820180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q11x66 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd4c944d3cb0298b281f069a0000006a801c8ead1d500001c4904e0d0000005000000c0000006000000391f8a19a000014920002f0000000018000000a000001800001d2373f7a00000c920802018000001800802008020080200802009223845000001750400000281
private def o6q11x67 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd4b6a141cb0298b281f069a000001400000354000000c0723f142140000712413834000001400000300000000000180e48dcfd6800005248000bc0000000001800001d244707200000c9208020180000018008020080200802008020092fc169000001750400000281
private def o6q11x68 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c4ade1e9cb0298b2800da8000005000000d50000003002373eca0000389206834000001400000300000000c00000122382900000a49000000000c0000000000a000001800001a4bf056400001924201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q11x69 : List Note := unpackNotes 45 582 90 90 579 582 0x61e960507658141b375278e9e72c0a62ca07c1a68000005000000d5000000019c92237e100001c4904e0d0000005000000c00000003000003925f829a00001492000000001978000000000a000001800001d289e12a00000c92080201800000180080200802008020080200962e2f9000001750400000281
private def o6q11x70 : List Note := unpackNotes 45 582 90 90 579 582 0x187a58141d960506cdd49aee3bcb0298b281f069a000001400000354000000c0724bf04140000712413834000001400000300000018000000e4a2784280000524801780000000006000000280000060000064b1717680000324820180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q11x71 : List Note := unpackNotes 45 582 90 90 579 582 0x61e960507658141b375250a6a72c0a62ca07c1a68000005000000d5000000301c944f03d00001c4904e0d0000005000000c0000000000060392c5c5ba000014920002f0000000018000000a000001800001d2f556da00000c92080201800000180080200802008020080200993a0fd000001750400000281
private def o6q11x72 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb028366ea44c906e5814c5940f834d000000a000001aa007258b8a440000712413834000001400000300000000003000e4bd55ae80000524801780000000006000000280000060000064c9d0788000032482018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q11x73 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9b11ea63872c0a62ca0036a0000006a8002f5562a0000389206834000001400000300000018000000193a0e100000a4900000001800000000000a000001800001a693c29400001924201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q11x74 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd46eb4a1cb0298b281f069a0000006a801c993a09900001c4904e0d000000180000000e4d2784c8000052480000000cbc0000000000280000060000064dff8d08000032482018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q11x75 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd46239dfcb0298b281f069a0000006a801c9a4f05100001c4904e0d0000005000000c00000060000003937fe322000014920002f0000000018000000a000001800001d3cbe3ea00000c920802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q11x76 : List Note := unpackNotes 45 582 90 90 579 582 0x1e960507658141b375166480f2c0a62ca07c1a68000001aa00726ffc5240000712413834000001400000300000000003000e4f2f8f280000524801780000000006000000280000060000064fce9f6800003248201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q11x77 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9ba898230f9605316503e0d340000028000006a801c9e5f19900001c4904e0d0000005000000c0000000000060393f3a7ba000014920002f0000000018000000a000001800001d446d5a200000c92080201800000180080200802008020080200a5af345000001750400000281
private def o6q11x78 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c439115dcb0298b2800da8000005000000d50000003003f3a72a00003892068340000014000003000000180000002236ac100000a49000000000c0000000000a000001800001a96bccd400001924201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q11x79 : List Note := unpackNotes 45 582 90 90 579 582 0x61e960507658141b3750bc81872c0a62ca07c1a68000005000000d5000000301ca236a7900001c4904e0d0000005000000c0000000300000394b5e65200001492000000001978000000000a000001800001d4cd170200000c92080201800000180080200802008020080200aa30c39000001750400000281
private def o6q11x80 : List Note := unpackNotes 45 582 90 90 579 582 0x7a58141d960506cdd41a54efcb0298b281f069a000001400000354000000c07296bcb840000712413834000001400000300000018000000e53345b880000524801780000000006000000280000060000065518616800003248201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q11x81 : List Note := unpackNotes 45 582 90 90 579 582 0x61e960507658141b375005bd132c0a62ca07c1a68000005000000d5000000301ca668b2900001c4904e0d0000005000000c000000000006039546183a000014920002f0000000018000000a000001800001d55f547200000c92080201800000180080200802008020080200ad69481000001750400000281
private def o6q11x82 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366c4073b68cb0298b2800da8000005000000d500000030054617aa00003892068340000014000003000000180000002afaa2900000a49000000000c0000000000a000001800001ab5a51c400001924201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q11x83 : List Note := unpackNotes 45 582 90 90 579 582 0x1e960507658141b375095eefb2c0a62ca07c1a68000001aa0072abea7840000712413834000001400000300000018000000e56b4a328000052480000000cbc000000000028000006000006578b670800003248201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q11x84 : List Note := unpackNotes 45 582 90 90 579 582 0x1e960507658141b3750af2b132c0a62ca07c1a68000005000000d5000000301cad6941d00001c4904e0d0000005000000c0000006000000395e2d9a2000014920002f0000000018000000a000001800001d63628d200000c92080201800000180080200802008020080200b554701000001750400000281
private def o6q11x85 : List Note := unpackNotes 44 582 90 90 580 582 0xf4b0283b2c0a0d9ba87e7fc59605316503e0d34000000d500395e2d9120000389209c1a000000a0000018000c1d1250307449c003963628b200001492005e00000000018000000a00000184a6dcf4129b73b00065aaa37a8000032482018000003000000140000030260b6e1404c16dc18080200976e361012edc6be02008020efb8a4067379d9d00000175
private def o6q11x86 : List Note := unpackNotes 44 582 90 91 579 581 0x12c0a0ecb028366c426560c65814c594006d4000000d500063628220000389206834000000a00000180000006002536e7a04a6dcec0006aa8dca0000149200000001800c16dc28182db83000000005000000c176e36102edc6be0009588b11d0000064908d02c2781074cd1b02000000a000001824125a9204824b51c0804025807fca04b00ff8c08042d0be5408346951813379d9d00000175
private def o6q11x87 : List Note := unpackNotes 43 582 90 91 580 581 0x960507658141b362185ff732c0a62ca0036a0000006a800355469d00001c4903460b6e046860b6dfc000003000176e36102edc6be000588b10d00000a490d02c278074cd1b002092d4904125a8e00000000a00000185807fca0b00ff8c002d0be544ae2fbc88000032484521c74c08b5a0d78103cd3f3000000c133c75d502355458e04352e11c0839a5608193983432242049331e04681613c0869aeaf813379d9d00000175
private def o6q11x88 : List Note := unpackNotes 38 582 90 91 580 582 0x1e4b0283b2c0a0d9ba87e9922cb0298b281f069a0000006a801c9b9c5ae80000e2482721525691a1a0584b000000c074cd1b002092d4904125a8e001ab430f9c800005248092663c0d02c2780d35d5f2b28c571d0290e3a605ad06bc01e69f9800000619e3aea81aaa2c701a9708e01cd2b0457662083880000328821a6bab6000001819450b8ea24116b41af0103cd3f701934f0112341925a1b1e241185d13900000175
private def o6q11x89 : List Note := unpackNotes 33 583 90 92 581 582 0xf12c0a0ecb0283637508dbb82cb0298a940f81a6800000195004125a927223d8cd100001c4480e695824e1a780890d0681612c00000301a6babe0518ae3a0bdd76521144dd560079a7ee0678ebaa4a40c6a0900000a44920734ac1030d02c2780fae6da80867685946c77596fe01a6babe3228c5721000000c7a473cf15c2403cd3f70d19e3aea8087eb9574000019220a42f46b240000031a0834d757c06225717d2000002cd
private def o6q11x90 : List Note := unpackNotes 30 583 90 26 581 582 0x3c9605074b0283637516e5ef52c0a62a501e69fb1f0bd1ac41a683d397e000000ca834d757828c571c6a5db57100000711203cd3f64634f011034293527800000309dadb181f5cdb414fa71c075bc68a034d757828c571c3a979118000002912081e69fb01149a938020a4e8980415be510086864fb0b276b6c61a3eb9b700000030e27165dc241a6babc1462b8e018b102eac00000ced
private def o6q11x91 : List Note := unpackNotes 30 583 93 28 583 581 0x1de941ddbf0cec5329401e69fb018a977012c0a0d8d8859207d04b0298a9401e69fb00d3c0440da82a8d3e4000000654069aeaf01462b8e025e443c0000038890079a7ec683e62d903406864f90000001813b5b6300fae6da2229f4e381633ba7af0069aeaf01462b8e02f9426200000148908079a7ec081a193ec080a4e898089035533c09084ed6d8c083eb9b7000000060809c9a54242069aeaf021462b8e020a0a8de000000ced
private def o6q11x92 : List Note := unpackNotes 25 583 64 28 580 582 0xca68c93d5873b8b312828c571c003c04c03cc1361291a3750b240fa04d84a71250518ae3800f824355140069a0aa34f9012a07d736d00029f4e38006205f73f738120a315c7001f0358512800d01a193e4040149d13001d12a04c20013935a11ab001207d736d001114fa71c000101dc5170a090643771a4800483220c104e003410149d1300019090d543011a083eb9b68000c8411f710671
private def o6q11x93 : List Note := unpackNotes 22 583 64 28 581 582 0x652afc082c39dc598940fae6da001e02601e609b0948d1b886bf1aa026c25389281f5cdb4006c121aa8a0034d0395e37009500a4e8980012a04c2002100a17a19c0903eb9b6800981ac2894006b2108579c012602a9107002a1825cd0001e28864f700120149d13000d12a04c2000104367710a09062083a000029410149d13000101b7d170671
private def o6q11x94 : List Note := unpackNotes 19 584 93 28 581 581 0x12afc08386762992503eb9b68026cd3204b028361b10d7e35409605314940fae6da006b0a2506c4050832600000031500a4e89809502610021b3af800000e212d07d736d0101c876b0342036bf6100000018202a9107021825cd00e2133215048052744c04a8130806216740a8000003da1
private def o6q11x95 : List Note := unpackNotes 19 584 93 28 579 70 0xca218ce370cec5324a280a4e8983c1366990258141b0dc4502e6b825814c52514052744c3606b0a25069a0fd364e00000018a8a02a9107050c12e68088561edc800000e2120149d13001c876b034176bebe000000180b29745012e91a201bf66e7048055220e0304b9a0016740a8000003da1
private def o6q11x96 : List Note := unpackNotes 19 584 93 28 579 69 0x1510c671b867629925280a4e89828303ffa04b028361b1140b9ae0960531494a0293a260a0390ed606c4066a464000000315280aa441c286097340288897e3800000e2120149d130032ba3e03408074fc000000180b29745012e91a201999bc7048055220e0304b9a0011baa68000003da1
private def o6q11x97 : List Note := unpackNotes 17 584 64 28 580 581 0x2218ce35873b8b30940293a260002ca31c81361291a1b1140b9ae04d84a71128052744c000195d1f00036209d2c6f011500aa441c000c12e680002f2de303809080a4e89800190156ad60111082ca5d1400109748d100020f582cb0009080aa441c001916c19081ea5
private def o6q11x98 : List Note := unpackNotes 15 584 64 28 580 70 0x65064d0bec39dc5984a280aa441c0078594639026c2523436d16a9f4504d84a71128a02a9107002e065747c000d2407d49f8022a282ca5d1400284ba46880068d1aa578e02402a910700240fa93f0045520721dac001a0594ba28001184dda1ea5
private def o6q11x99 : List Note := unpackNotes 12 584 64 28 580 70 0x19419342fb0e77166128a12e91a2001e00bf63a09b0948d0d945aa7d14136129c44a284ba468800783ceb8b40034501f527e008a9a0a68b6400031083fc00064f5960e025a09a4594024a9065b6941ea9
private def o6q11x100 : List Note := unpackNotes 11 584 64 27 580 69 0x32f54c442c39dc5984a50a68b64003c02fd8e826c2523437a6ba8990136129c44a50a68b64001c3ceb8b400352272f858022a033ba72000400ef000021bdc963809482ad3201ccd
private def o6q11x101 : List Note := unpackNotes 10 584 93 27 580 69 0x15ea988870cec5324a50a68b640a070b7c0258141b0d89aea2640960531494a14d16c801d952541a08fbcee00000018a80cee9c80801de00948d5f6c00000a9d5
private def o6q11x102 : List Note := unpackNotes 10 584 93 27 579 69 0x2bd53110e19d8a6494a14d16c8142d6d5e04b028361b135d44c812c0a6292829a2d9002250b083403e9fba000000315019dd3901003bc0048d5f6c00000a9d5
private def o6q11x103 : List Note := unpackNotes 10 584 93 27 579 69 0xcb9bc897e19d8a6494a06774e43c2d6d5e04b028361b93d015ba12c0a629280cee9c802250b0834179091400000031501aa481808d6ace048d5f6c00000a9d5
private def o6q11x104 : List Note := unpackNotes 10 584 93 27 579 69 0x2b9bc897e19d8a6494a06774e41439da2b04b028361b13d015ba12c0a629280cee9c8036144203404bf11e00000031501aa481808d6ace048d5f6c00000a9d5
private def o6q11x105 : List Note := unpackNotes 9 584 64 27 580 69 0x2b9bc897b0e7716612940cee9c8005198329209b0948d0d89e80add04d84a711280cee9c80090d533e202420354903000235ab3800246afb654d5
private def o6q11x106 : List Note := unpackNotes 9 584 64 27 579 69 0x156ce8db961cee2cc25281aa481801633065241361291a1b5439193009b094e22501aa4818002968f7c0242182273d0000919d6000246afb654d5
private def o6q11x107 : List Note := unpackNotes 9 584 64 27 579 69 0x156ce8db961cee2cc25281233ac001627d046c1361291a1b1439193009b094e22501233ac0001e32ec4024212876e10002a6082000167e4aa54d5
private def o6q11x108 : List Note := unpackNotes 8 584 64 27 580 69 0x2ab035efec39dc5984a512876e1002c4fa08d826c2523436ab0beed4136129c44a12876e100248aff5d0092828d70c400167e4aa54d5
private def o6q11x109 : List Note := unpackNotes 8 584 64 27 579 69 0x45606bdfd873b8b3094a146b86200385cb3c304d84a4686b5617dda826c2538894146b8620008aff5d009280facdb40007e213654d5
private def o6q11x110 : List Note := unpackNotes 6 584 93 27 580 68 0x15606bdff0cec5324aa146b86269920cdf0960506c35ae379ee84b029829a03eb36d00fc426c00000a9d5
private def o6q11x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c0a2004c3c454d5
private def o6q11x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad325
private def o6q11x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad325
private def o6q11x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad325
private def o6q11x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad325
private def o6q11x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad325
private def o6q11x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad325
private def o6q11x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad325
private def o6q11x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad325
private def o6q11x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad325
private def o6q11x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad325
private def o6q11x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad325
private def o6q11x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad325
private def o6q11x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad325
private def o6q11x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad325
private def o6q11x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d31
private def o6q11x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d31
private def o6q11x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d31
private def o6q11x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d31
private def o6q11x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a698
private def o6q11x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2ac
def plan6q11 : List Round := [(10,o6q11x0),(61,o6q11x1),(119,o6q11x2),(348,o6q11x3),(543,o6q11x4),(1166,o6q11x5),(2947,o6q11x6),(3848,o6q11x7),(7809,o6q11x8),(11774,o6q11x9),(14245,o6q11x10),(20332,o6q11x11),(32877,o6q11x12),(50489,o6q11x13),(57691,o6q11x14),(83963,o6q11x15),(105882,o6q11x16),(118326,o6q11x17),(162292,o6q11x18),(197743,o6q11x19),(261426,o6q11x20),(368872,o6q11x21),(433585,o6q11x22),(468962,o6q11x23),(546165,o6q11x24),(588159,o6q11x25),(679364,o6q11x26),(1083936,o6q11x27),(1227083,o6q11x28),(1467814,o6q11x29),(1555421,o6q11x30),(2053685,o6q11x31),(2166190,o6q11x32),(2531555,o6q11x33),(2941299,o6q11x34),(3240818,o6q11x35),(3732271,o6q11x36),(4277607,o6q11x37),(4472013,o6q11x38),(5545264,o6q11x39),(5781200,o6q11x40),(6275577,o6q11x41),(6534330,o6q11x42),(8258831,o6q11x43),(10304056,o6q11x44),(11063491,o6q11x45),(11458577,o6q11x46),(12280398,o6q11x47),(13595036,o6q11x48),(14055844,o6q11x49),(16538025,o6q11x50),(18176960,o6q11x51),(19934794,o6q11x52),(21817143,o6q11x53),(22473252,o6q11x54),(24530581,o6q11x55),(25978498,o6q11x56),(26726033,o6q11x57),(30708545,o6q11x58),(37011975,o6q11x59),(38978966,o6q11x60),(39991354,o6q11x61),(42075163,o6q11x62),(50015053,o6q11x63),(53741324,o6q11x64),(60409697,o6q11x65),(61814515,o6q11x66),(64697512,o6q11x67),(69209634,o6q11x68),(75588028,o6q11x69),(80653661,o6q11x70),(85969737,o6q11x71),(89656928,o6q11x72),(95408521,o6q11x73),(103502487,o6q11x74),(107737340,o6q11x75),(116595554,o6q11x76),(128423603,o6q11x77),(130893217,o6q11x78),(143779788,o6q11x79),(146467188,o6q11x80),(154755766,o6q11x81),(160473625,o6q11x82),(169345680,o6q11x83),(181741270,o6q11x84),(188188231,o6q11x85),(191475284,o6q11x86),(198178383,o6q11x87),(219346552,o6q11x88),(234371394,o6q11x89),(242166869,o6q11x90),(258339575,o6q11x91),(266723142,o6q11x92),(279679019,o6q11x93),(307000902,o6q11x94),(311742141,o6q11x95),(356925699,o6q11x96),(373025107,o6q11x97),(401060175,o6q11x98),(418622279,o6q11x99),(436754938,o6q11x100),(442928057,o6q11x101),(461840496,o6q11x102),(494699149,o6q11x103),(515237580,o6q11x104),(536408990,o6q11x105),(543609010,o6q11x106),(565644440,o6q11x107),(588343089,o6q11x108),(603850478,o6q11x109),(611718133,o6q11x110),(660550758,o6q11x111),(703429984,o6q11x112),(712250315,o6q11x113),(730139562,o6q11x114),(757602647,o6q11x115),(785833279,o6q11x116),(795416501,o6q11x117),(854769496,o6q11x118),(875272801,o6q11x119),(906716613,o6q11x120),(949950439,o6q11x121),(1006145595,o6q11x122),(1052867449,o6q11x123),(1113536148,o6q11x124),(1163928766,o6q11x125),(1202831123,o6q11x126),(1242700611,o6q11x127),(1269825410,o6q11x128),(1325404700,o6q11x129),(1368271485,o6q11x130),(1397421386,o6q11x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q11x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q11x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q11x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q11x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q11x4 : List Note := unpackNotes 44 583 72 72 584 582 0xb4067ea468040045e0200200200213e06284140c010010010011ccdabb8800bc06000503000000000e429001780003000281800000088cac8a9904010904820088d282c1
private def o71q11x5 : List Note := unpackNotes 44 583 73 73 584 582 0xa406bf6562010010011780800800800800800857858806008e6ad26ad0000bc00000600501800003911ce2000178005018000003000042248a45928069400904922bf90ce9
private def o71q11x6 : List Note := unpackNotes 44 584 74 75 584 582 0x2901707c690abc2c4018022f010010010010010010010010011cd59535a40002f0000000000060721065680005e0000000a0180000190031c400481258226b58439bd
private def o71q11x7 : List Note := unpackNotes 44 584 75 76 584 579 0x525e509080400400c008008578588028030040040040040040042acdedc880002803000000000000060013f2d200000000000000050060007e2b400481201acca8a5f1
private def o71q11x8 : List Note := unpackNotes 44 585 76 77 584 582 0x29014adcb2844020020022f010af0b100180200200200200200239ab245a5280000c05e00000a0060000000390d9ce440000a00605e00180000000000a8a83ec5a42a00480900964a229b15
private def o71q11x9 : List Note := unpackNotes 44 585 76 77 584 582 0x290170ff128d4020020022f010010010010010af0b100180200239ab4a7cb480005e00000600000003911ed2940002f00000500300001800000a928c7ce344a0048090057e2256b39
private def o71q11x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c0321221992941202c940031280d15b294c836d
private def o71q11x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff714800000000000000500180006001223dd2d209009400312802b01d55c3a1
private def o71q11x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a001800000000000000300091b6e7148240250006250056f4aa88bd5
private def o71q11x13 : List Note := unpackNotes 44 586 78 80 584 582 0x16809e53f9620e8040045f5e00062c4001400300400400400400400400400473564ee73c4800bc00005000c0000000000003390c23b0ea0000c05e0000280060000000000642442cd121024058480480d318d1d89a625
private def o71q11x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa789001780000600000000004454600cc3882a004804804b82aace264d
private def o71q11x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001525138ba78509400900900561ba32fe671
private def o71q11x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006019091e21bcb50240592800184a03456cb23cdf6a5
private def o71q11x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006001244eb455d024025000184a00aedc66c0b6d9
private def o71q11x18 : List Note := unpackNotes 44 586 80 82 584 579 0x986178622148040042bc2c4000500030040040040040040040040042ac8e278e3d00000000500030000000001800001fc7dfd240000a0006000000000000000180048c8f6c9da04804a00030940158d347d6170d
private def o71q11x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c00000000000180048fda67f450240250000c12802b5ecad69b741
private def o71q11x20 : List Note := unpackNotes 44 586 81 82 584 582 0x1480a745f3a390640200215e2fb10000c010010010010010010010011cd59db36edb10000bc00028000c0000000001c8c2eb618a800000602f0000a000300000000003a1a46e7a38f40d0161200028000c0901a5bbc42f66c78d
private def o71q11x21 : List Note := unpackNotes 44 586 82 83 584 582 0xb404dda9b76ba068040045e0200200200215e0000c58800050000c010010010011cd593a234e8f4005e0000600001400030000000000721db0e76d8800bc00000a000180000600000000044646151986220c8012012010ca5a999fa7b5
private def o71q11x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c00000000030000421da7e76d88b250000612801201248adebbdcabe7dd
private def o71q11x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c200000000000005000060000180000273964e8f4250000304a00480242bcc6e60c52c11
private def o71q11x24 : List Note := unpackNotes 44 587 83 84 584 582 0x5202520d6a41d410abc2c40000c0117808008008008008008008008008e6ac8ce5d19d680000028000302f0000000000000301c8823ed049280005e0000000000000a0000c064375e66ed840048024b044d621fd6a96cc65
private def o71q11x25 : List Note := unpackNotes 44 587 83 84 584 579 0x96171ac2ed042010010000300200215e1620000a0000c010010010010010010ab29063520f2000000a0000c0000000000000018008ce0d19d680000028000300000000000001045ba0925001200900d663e17871ac99
private def o71q11x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e000030000000000008889199d919d48110024012014d5b76c8baccc1
private def o71q11x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000a90948039483a821002401200cecd0ada580ce5
private def o71q11x28 : List Note := unpackNotes 44 587 84 85 584 579 0x4b85a6b85ba0080080080080080080080080080000c0080085780a2d6ea2da200000000006000000000a0000600000cc19ccc24400000000000a000060000060000000422c27f2c2ed04200480240198663eeedbad19
private def o71q11x29 : List Note := unpackNotes 44 587 85 85 584 582 0xb404dc8566e43105a01001178080080080080080080080080085780000ce45c2c32e16e800bc00000000001800001c8a2d4e516d10017800000000000280000c00000c00190cc07c661220164a0000182501a334edc584f30d4d
private def o71q11x30 : List Note := unpackNotes 44 587 85 85 584 582 0x5a0274d773a6c08210085780000cbec40000a0000300400400400400400400400400473566e41f3721a800bc00000000000000301c8b85665c2dd00178000000000001914598ca2da20161200901a6b90ab99e774d9d
private def o71q11x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e000018000000000004444b84de5c2dd022004802400dcb2ce806823a432adc72dcdb9
private def o71q11x32 : List Note := unpackNotes 45 587 85 85 584 579 0x1515c7a8ae640a804004004004004000060040042cc2d40000a000030040040042bd348969a4650000030000000000280000c0000000074d5b3a6c2800000003000000000000226e3c73721a8110024012006e596740344289b69f544aded
private def o71q11x33 : List Note := unpackNotes 45 587 86 85 584 579 0x15f15997c57a054020020020020020000300200216616a0000500000c010010010af515c194573a00000600000000000000a00001800009a43b2691940000000300000000a0000180000000089d344c74d81022004802400dcb2ce806885b33e32c664e21
private def o71q11x34 : List Note := unpackNotes 46 587 86 86 584 582 0x16809b9e5e6e79c809008008bc040040040040042cc0000316a00002800006008008008e6bcbe2a72f8b04005e0000006000000000028000060001c8a2b7328ae74005e000000001800000002800006000108fc1a926919478cb2cb3600001819002401202544af8808e89d6ab66d24e51
private def o71q11x35 : List Note := unpackNotes 46 587 86 86 584 582 0x520279b979e6e6a0b4020020022f010010010010010010010b70b9000006e6ccdcf23373cf40002f000000000060000028000060001c8be2972f8b040002f00000000000500000c00000600108a2b2b28ae7402895f113093cc14c02432cb2cd8000060640890e6283bb3f54e85
private def o71q11x36 : List Note := unpackNotes 46 587 87 86 584 582 0x2d0146177c8c2f48210085b8000065f7200002800003004004004004004004004004004736679b918f373900178000000000000003000001400001b91b9e26373cf4005e0000000000005000006000108be25317c582026120090144af88093cc14c024d318423460551eec9
private def o71q11x37 : List Note := unpackNotes 46 587 87 86 584 582 0x290150554ca0aae811008008008bc042dc2e400000c010010010010010011cd9a30ba64617b40000003000001400001af00000000000e479b878f37390000bc000018000000000000014000019515373b3c6e79e815002401202895f5000006049e60a601221a4edb66467eeed
private def o71q11x38 : List Note := unpackNotes 47 587 87 87 584 581 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c00000300000000003a22e1e35479b9c811ba3d7cf8004802402895f10123cc14c02442c1acf6d2e18f21
private def o71q11x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c00000052121f80848c2f68095c557250280000302a47af9f000900480512be21242b032b74c9b4f51
private def o71q11x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c000003012849414ef282ac202402895f117091e60a6012155c940a00000c0a91ebe7c02243790517d8ca8f85
private def o71q11x41 : List Note := unpackNotes 48 587 88 87 584 582 0x14809d76bb1d76c5032010010bb17de800000c010010010010010010010011cdb9b247b1b24910000bc0000000000391a08d31a08fd0000000602f0000000000001400000c004a12cac41453fc240491ebe7c018ac2646d8ac25c00a257c4048f305300944b671e88c79754fc5
private def o71q11x42 : List Note := unpackNotes 50 587 88 87 584 582 0xb404f56dd8f56e280d008008bc040040040042fc000018c100000a000006008008008008e6ecebb578ebb64800bc00000c0000028000018000000000391b24671b24910017800000006000000000c546b8546823f4f88a4070301123d7cf8031584c862b097002895f5000003128b65e206a9c686096bf5e6d216d8fed
private def o71q11x43 : List Note := unpackNotes 50 588 88 87 584 582 0x29014d8ce64d8cf2062010010011780800800800800800863864800000c011ce19eadaf1eadc90000bc000000001800000500000300000723aed3e3aed92000178000028000018000000000060000b46c907c6c92442895f108b65e21538d0c8d49441408a4070300891ebe7c018ac26431584b8a96fe0eedbe36a9821
private def o71q11x44 : List Note := unpackNotes 50 588 88 87 584 582 0x5202c1829cc182c40858e1920000030045e0200200200200200200200200239c34d8cce4d8cfa00017800000000000000c0e47ab67c7ab7240002f00000000005000003000005a3aecb63aed92018ac26431584b918000028000018512be2116cbc42a71a18525105022901c0c022a96cb9b6dd95b39855
private def o71q11x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e00000600000000000000280000181a86a902451eadc900d8d1ebe7c018ac26431584b80144afa80000188b65e21538d0c2928828498be0f1df6d1fd88d
private def o71q11x46 : List Note := unpackNotes 51 588 89 88 584 582 0x4d7312c6b98aa02a0100100100100100000300200218e19200000a00000300400400430ccfc58c67e2fa000000c0000000000140000060000000030608b18305a80000002800000c000001800000000000b514c51226c67d4e12d2f1ee00911ebe7c00c561320c5612e002895f1045b2f1054e3430525109000001862aa5b5b157fc18c1
private def o71q11x47 : List Note := unpackNotes 51 588 89 88 584 579 0x139a80f1cd40c80a80400400400400400000c00800865866800002800000c010010010c735cc3f1ae62c8000003000000000000000a00000300000cfc54c67e2fa00000000300000000140000060000000080c85118305a812d2f1e600000300911ebe7c00c561320c5612e002895f1045b2f1054e343052510506ad01e9b3c46398f5
private def o71q11x48 : List Note := unpackNotes 51 588 89 87 584 579 0x2ff509c7fa86202a0100100100100100000600400432c33400002800000c010010010c773500639a81d000000c00000000000000500000180000d730bc6b98b2000000006000000000000a00000300003e9bc48cfc5f409d2f1ee00923d7cf8031584c862b093000001802895f108b65e21538d0c292882835ef059b6ca6e9929
private def o71q11x49 : List Note := unpackNotes 52 588 89 88 584 582 0x2d0141fe0320ff068048040045e02002002002002196000006334000014000006008008008e71cff506c7fa86a002f0000000c0000000000140000060001c8e69fcc73503a002f000000000300000000140000060001a871992c6b98b214944141f3e974ac6f10ce025a5e3dc01223d7cf8018ac26418ac24c00000600512be208b65e21a6305fa43a09861959
private def o71q11x50 : List Note := unpackNotes 52 588 89 89 584 582 0x2d0126d2b393695b40c4020022f010010010010010010010010cf0000018d1000002800000dce5907f7dc83fc22002f00000000000c000000050000018000721fea058ff50d4005e000000000000030000d439a7ab1cd40e8144af88116cbc4ac54e343029288281f3e97406f10ce024d2f1ee00908f5f360000030031584c818ac25c44d6123e3bd664b598d
private def o71q11x51 : List Note := unpackNotes 52 588 90 88 584 582 0x29015557471555d440859e1a2000000c0117808008008008008008008008008e72d36956c4da5710000bc00000000000000c00000140000037241fde7107f8440002f00000000000140000030000d47fa78e1fea1a8031584c831584b9580512be208b65e20a9c6860a4a20a0f9f4c20000018378867012d2f1ee00954d7747ad6100ccd9c1
private def o71q11x52 : List Note := unpackNotes 52 588 90 88 584 582 0x5202bb301e2ecc0c8088040040045e0219e1a2000000c010010010010010011ce5aaab9d8aaaeaa00000000c0bc00000000003926d2a389b4ae200017800000c0000000000000028000006e54d66ba20ff088378867012d2f1ee009ac8f5f3e0062b099062b09700144afa8000006116cbc41538d0c149441444d75b6e664fe0fd9f5
private def o71q11x53 : List Note := unpackNotes 54 588 90 89 584 582 0x2d0133373f8ccdd12008008bc0400400400400400433c00000634400000a00000180200239cb2ecc018bb303a002f000000003000000280000060000000391555cac555755000000028000006bc000000000030000001a84147c226d2b882a71a181494414ac7cfa5d01bc43396929451a4e7f0dc1811ebe7c0062b099031584b800512bea000001911d940608883fc2204208c85982d64fe0f9a09
private def o71q11x54 : List Note := unpackNotes 55 588 90 89 584 582 0x14809a60c5c69831d029008008008bc0400400400400400400400435c723337398ccdd120001780000000000030000002800000600391765fcc5d981d0000bc00000001400000300000000000301c81ab36a2aabaa831584b8000001400000302895f12f116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7cf8054c689f54226d2b881882996e9000000c0848513b8691df09a29
private def o71q11x55 : List Note := unpackNotes 55 588 90 88 584 582 0x1680b995eb8e657c203a0100117ed8000018dd000005000000c010010010010010010010011cebb4c1858d30642002f00000000000000000ce4ccdcb63337448000003017800000000000002800000600390af4078bb303a11ebe7c05e62b099062b09700144afa8000006116cbc41538d0c14944141f3e9740de219c2528a34442422098c5557550090a65ba40000030d4e75546df8475a85
private def o71q11x56 : List Note := unpackNotes 59 588 90 88 584 580 0x179f81f1e7e0a40740200200200000600400436c37400001400000300400400400400435dccaf3c732be500000000014000003000000000000000c1a60bcc69832100000060000000000000007af9ec666e8908f5f3e0062b099062b09700144af8822d97882a71a1829288283e7d3080000060de219c2528a34d321f0c8bb303a73a80a1814cb728095702a9004884f87dc119093e63000000c064444924f8734dbc5a95
private def o71q11x57 : List Note := unpackNotes 60 588 90 89 584 582 0x29013ebd4d8faf54a01a010010011780800875876800000300400400400400473ce79f8131e7e0b40000000032f00000000028000006000000723995dd8e657ca00017800000a000001800000180000000039008cfc469832107cfa5d01bc43382528a34bcfe1b83023d7cf800c56132062b097000a257c408b65e2054e3432d09d6e6c28ccdd12012186f10ce26121188150048750143014cb728092b8154802409f0fb84948ece0279273d9ad1
private def o71q11x58 : List Note := unpackNotes 60 588 90 89 584 582 0xb405205a8e4816a681a8040045e020020020020020020021de0000031e2000005000000c011cf59f5ea3c7d7aa900178000000000c000000a0000018000001c8f3f0063cfc16800bc00000000005000000c000000c00000e44a95831ccaf94116cbc40a9c6865e29288281f3e984000003037886704a514683f86e0c08f5f3e0031584c818ac25c0222bc41e891a60c840541bc43380908c40a80243a80a180a65b940495c0aa401204f87dc10993db47f8e261af9
private def o71q11x59 : List Note := unpackNotes 61 588 91 90 584 582 0x3bcadc58715b8b1a06af100000140000018020020020020020020020020020000018010010eb240b4dc4816a8800000000000060000000000028000003001f5e9fc3ebd5480000000000000500000060000003000000145872c3cfc168116cbc4054e3430149441407cfa5d00de219c094a28d03f86dfc000001811ebe7c0031584c80c5612e021437eb4a1ccaf94d888c2ffb6000000c0440de219c04823102a009075014300a65b94048ae0552009013e1f7042549c9ec626581b2d
private def o71q11x60 : List Note := unpackNotes 64 588 91 90 584 582 0xf32dc06cc5b80dc81abd400000500000060080080080080080080080080080000060040043bcadc57715b8b2200000050000006000000000003000000000902d271205aa20000000000000006000000000a000000c0054e4470faf552045b2f101538d0c052510501f3e974037886702528a340fe1b7f0000006047af9f000c56132031584b80215295d0f3f05a84345b9a59006b62f468dc03788671916bac9a2629138cc00000181d4050c02996e50d21a0a720e2d80a3c013e1f704a76878acd59161b61
private def o71q11x61 : List Note := unpackNotes 66 588 91 90 585 582 0x1fe5de1418bbc28903540400000500000060040020010008004002001000800400000300100083ecb701a316e037a00000050000006000000000003000000000adc56715b8b220000005000000600000000000000c0000006796ef1205aa2045b2f101538d0c052510501f3e974037886702528a340fe1b83011ebe7c0031584c80c56126000000c0211a6e10faf552b43e7d2e80801494f270402d6605e8d1b806f10ce05aeb2681489c66000000c0ea0286014cb72821a0a7205b01478027c3ee062976cbad4f8989b95
private def o71q11x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f40000014000001800000000000006000000852f2f15b8b2208b65ea000000c1538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f0018ac2640c5612e00ff7a1c8902d5107cfa5d000a4a780805acc17a346e037886705aeb26829138dc0ea028602996e5086829c82d80a2c000001809f0fb80adc304443ebd5480a90de219c2211ed8a2d4f8985bb1
private def o71q11x63 : List Note := unpackNotes 71 588 91 90 585 582 0xb61e75691d8ead24102944400000500000060045e01000800400200100080040020010008e61662c5858c58b210000002800000302f0000000000000180003917784c62ef0a34000000a000000c0bc000000000000000180e42a28598b701bd0315849800000302f0512be2022d97880a9c686029288280f9f4ba01bc4338129451a07f0dc1808f5f3e039436ed422b7164416c0516000000c027c3ee5e23f278407cfa5d0005253c02016b302f468dc037886702d759340a44e3701d4050c02996e5190ac095092240b5440547068c6f25e00d037886700d10c82d4000001806820a65b94041a1f28a4dcd042dbc9
private def o71q11x64 : List Note := unpackNotes 75 588 91 90 585 581 0x13f143ac7e287881480200108d847400000500000060040020010008004002001000845cead22f1d5a48a00000050000006000000000000000600000c58af718b164200000050000006000000000000000001800591183177851a062b093000000600144af8808b65e202a71a180a4a20a03e7d2e806f10ce04a514681fc3706023d7cf802123a7516e037a0b6028b0000006013e1f7023f278407cfa5d0005253c02016b302f468dc037886702d759340a44e3701d4050c02996e501579c403456e2c680ad42a5b8081009d4123c5e8d1b806f10ce345aeb268100497521c3a80a180532dca032553a76e5d3179bfd
private def o71q11x65 : List Note := unpackNotes 78 588 91 89 585 582 0xb4031b9fc72373fa203a0080045f2b0000018968000014000001801000800400200100080040023993bf1437c7e287a800bc0000002800000300000000000000067275690b8ead2450000000605e000000000000e47ddb1318b164208f5f36000000c0bc62b099031584b800512be2045b2f102a71a1814944140f9f4ba037886704a51469c80c27522ef0a341d404fc000001814cb7297a1a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468dc06f10ce0b5d64d2942cee945b80de83a809f800000302996e500970f2048024104f87dc042016b3231fe856c0a96e02004ea0905e8d1b80de219c16bac9a222967983cf0af705c31
private def o71q11x66 : List Note := unpackNotes 82 588 91 90 585 582 0xa402911c21922384d00d0040020011780400213709c800000180100080040020011cccd1b9fbb2373faa000000000cbc00000280000030000000000723f1432c7e287a80005e00000140000018000000c000000001c87f1b331d5a48a07cfa610000006037886702528a34bc7f0dc1808f5f3e0018ac264062b097000512be2022d97880a9c6867282f2c9462c59082f468cc00000180de219c0b5d64d2f1489c6e03a80a180532dca086829c816c051e009f0fb811f93c203e7d2e8002929e6a39061e45de14682f468cc00000180de219c0b5d64d2b004975203a80a180532dca5247025248c1d129f8027c3ee0100b5980ff42b602a5b808a824f759b116e0372012083788670110817309602504122625e2f0af705c35
private def o71q11x67 : List Note := unpackNotes 84 588 91 90 585 582 0x2900a5f82ce4bf05b40c40100080045e010008004002001000851c2920000006f686911c1b922385100900017800000000018000001c91b9fab2373faa00017800000500000060000000000030000723f1420c7e287a80a257c4045b2f101538d0cbc292884800000303e7d2e806f10ce04a514681fc3706023d7cf80062b099018ac25ce48a42b28ead245047e4f2800000303e7d2e8002929e5e0805acc0bd1a3700de219c0b5d64d029138dc075014300a65b9410d053902d80a3ce50bfff08c58b210100b57800000303fd0ad80a96e025e013a8240bd1a3700de219c0b5d64d00092ea4075014300a65b9411c094900e894fc8412681b428bbc2890090c3fd0ad80a96e021609046593c01206f10ce122d75934044a01ce72fc1f8bdc79
private def o71q11x68 : List Note := unpackNotes 86 588 92 89 585 581 0xd13c28c513c2a40c54f0da88000014000000c03401000800400200100080040000062972fc15712fc1710090000000000000180000000002800000192911c138911c28804800000000000014000000c0000000600002373ec62373faa0512be2045b2f102a71a181494424000000c3021f9407346a202016b307f0dc1811ebe7c0062b099031584b840c1ad43f143d423f27841a128a2054e3430100b57800000185e8d1b80de219c16bac9a0a44e3703a80a180a65b9421a0a720b6028f0f95c5e87569228100b57800000183fd0ad8152dc04009d4120bd1a3701bc43382d7593400497520750143014cb72847025240744a7e012c66df10c58b1d0090ff42b6054b7012255c1f48b2f468dc06f10ce0b5d64d0090c15e28024214cb72810805acc08193c1a043a5e810587dbb45c99
private def o71q11x69 : List Note := unpackNotes 83 588 92 89 585 582 0x1570fd64000000601a680401500400239a9d13c25c513c2b402413800000a000000601a00000000000003394bf051c4bf05c40240005e00000000000000500000037a911bf18911c288048031584c818ac25cbc0144af88116cbc40a9c67e00000060a4a20a17953b503f943f80805acc1fc37067217a85088dcfea814cb72843414e416c051e5e09f0f98000001847e4f0834251440a9c68602016b305e8d1b80de219c16bac9a0a44e37393d4e5843f143d40a65b94238129203a253f2f04f87cc000000c0805acc0ff42b6054b701002750482f468dc06f10ce0b5d64d00125d498b2332e21d5a48a0532dd200000060402d6600c9e0d04045a2959e144fe07fa15b02a5b8082ae0fa417a346e037886705aeb268a91a5a1202094772c4862c58e80682064f0680834923d6e00d04324a910587dbb45cb1
private def o71q11x70 : List Note := unpackNotes 78 588 92 89 585 582 0x41e0100375a5d8b8bac58b8c040940000018f800000a000000601a680150039513c20c513c2b4024138000000601a00000000390d883544bf05c4024100b5983f86e0cbc47af9f0018ac2640c5612e00144af88116cbc40a9c686052510900000037a3415288911c288048b5d64d052271b978ea028602996e5086829c82d80a3c027c3e6000000611f93c20d0945102a71a180805acc17a346e723664be88dcfea85aeb2680092ea4bc750143014cb74800000188e04a480e894fc027c3ee02016b303fd0ad8152dc04009d4120bd1a37394cac8f43f143d42d7593411a5a125e3a80a180a65ba4000000c0805acc0193c1a0808b45078513f81fe856c0a96e020ab83e905e8d1b8eb9e249a1d5a48a04225930a900000030112cb329a30064f06848246d054a0090c7fa15b02a5b8080824f29622009042231af599434661ccd
private def o71q11x71 : List Note := unpackNotes 70 588 92 90 582 582 0xf001ba962e2db162e30102503e0000014000000c034d000000601500391ad4eb6289e15a0120a9c6864e531f0f4000000c0340805acc0fe1b83011ebe7c0031584c80c5612e03945fe8d225f82e20120a9c6860100b59817a346e5e0de219c0b5d64d029138dc075014300a65b9410d053902d80a3c013e1f300000037a4bdf264488e144024152dc04004ea0902f468dcbc1bc433816bac9a00125d480ea027e000000602996e5065f9a640b6028f004f87dc02016b33904961122373faa054b70102ae0fa40bd1a372f06f10c600000060b5d64d0234b424075014300a65b9402016b3003278340808b4503c289fca4754ca487e287a8152dc042490a03e818a7f56b1b06f10c60000006845aeb268082016b3010f0107a362d25cbc0b329a30032783454601098878899e8b119528ded1a2e18a1d01
private def o71q11x72 : List Note := unpackNotes 63 588 92 90 581 582 0x1e003752c5c5262c5c60204a07c0cb2d080000018069a0b9280402a08f5f3e03919c91ea289e15a012027c3ee4e42debc4000000c0340805acc0bd1a3700de219c0b5d64d029138dc075014300a65b94e50c5718897e0b8804809f0fb80402d665e1fe856c054b7010013a8240bd1a3700de219c0b5d64d00092ea4075014300a65ba4000000de9bbbc0112238510090808b4503c289fcbc3fd0ad80a96e02055c1f4817a346e01bc431800000182d7593408d2d0901d4050c02996e500805acce45877f888dcfea830084c40899e8b2f0ff42b602a5b828000001848501f40a7f56b00de219c0b5d64d00805acc078083d02d25cbc0b329a3112edb1621f8a1ea05a20e154803410a96e0a00000060621987618044104dd47602d1247adc01a08aa64a9a2e18a1d01
private def o71q11x73 : List Note := unpackNotes 54 588 92 25 581 581 0x19659c00d8896f1002c5c60204a027c3ec10b7af0000000601b5206627c02a0ea028402996e4101bf7a144f0ad009013e1f634ce8446000000300d1e31f8e05e8d1b00de219816bac980024ba803a80a100a65b9066a3a584bf05c40244197c181e144fc07fa15a02a5b8002ae0fa017a346c037886605aeb260234b4200ea028402996e80000006488a40c024470a201218042600899e8a03fd0ad0152dc0024280f80a7f56a01bc431000000305aeb26047aea900ea02841065f0605994d1055e27408dcfeab230084c0100285a8987fa15a02a5b82000000322198761008813751d121e020f0101bfa9c18b329a23ab702b6b2a6991d35
private def o71q11x74 : List Note := unpackNotes 51 588 92 26 584 582 0x33af653b45b93c69481280a65b9078219058006ea12de20058b8c040940532dc87c33808500000018069a206627c02a037886602d75931c89ce358144f0ad009014cb722715f8fb0000000601a1e31f8e01fe8568054b700048501f0132d6ca00de21980b5d64c724d6c9d04bf05c402420cbe0c05994d12f00c9e0c030084c00899e8a01fe8568054b700048501f00a7f56a00de21980b5d6500000006c43d6abc0911c288048037f5380b329a2460193c180601098000285a803fd0ad00a96e08000000cc890a03e0101667ce0206f10cc4c4197c18026ea3a22385e80046e7f540848364592009040327830084821a840000000602a0868491eb600d0409ba8e808522694b2a6991d35
private def o71q11x75 : List Note := unpackNotes 44 588 92 26 581 582 0x3299933b5c9e34a409406f10cc3c10c82c003750f8104c2c5c60204a03788663e19c0428000000c034d059f8fe01503fd0ad00a96e00e466b97f0a2785680480de219938afc7d8000000300d0832f83016653440064f0601804260044cf4500ff42b402a5b80392cc843425f82e2012037886604197c18026ea3a5e0f01078006fea7016653440064f0601804260000a16a00ff42b402a5b8200000036233dc660488e14402410a43d780e263b844013751d13078083c320f9c8204c2cca68800c9e1000000064430084c00a409978a0048201816942c29672e86f4893c32c460961d69
private def o71q11x76 : List Note := unpackNotes 39 588 92 26 581 582 0xca664ced7278d2902502a5b800f0491eb600dd43e04130b171808128152dc00f820e156000000300d34167e3f80540193c180601098390a33c64289e15a012054b7004e1a6a090000000c03420cbe0c013751d00f0107808c4c3e03b37edc0064f0601804260d47536a7097e0b880480302d280a59cba56088ffe80683fc402bc3c64013751d00f0107808c4c3e029dbc1c0064f0601804268000000c8a4a5bb88122385100d0429672e808223ffa014802bd4a0090409ba8e8083c04200000003031043507802a080d6766c460961d69
private def o71q11x77 : List Note := unpackNotes 34 588 92 26 580 582 0x1948480e6e4f1a5204a00c9e0c1e0923d6c01ba8a014a0162e3010250064f061f041c2ac000000601a6810d41e00a809ba8e8078083c721d6aab0513c2b40240193c189c34d412000000180680302d280a59cba0111ffd00d07f88057878c8026ea3a01e020f1890e79c812fc171009040327830080605a50303a328a0273dd00d855f1b5014b39740223ffa150d07f881e1a679a4013751d00f01080000000c4e965fb8424470a202a0c829a78600d0741c6f06c46095dd81
private def o71q11x78 : List Note := unpackNotes 30 588 92 26 580 581 0x48480e6e4f1a5204a00c9e0c01070aa00362280528058b8c040940193c18069a824000000300da87d635f00a809ba8e8078083c081f1150a2785680480327830d0f2c8e4000000601a147f2e2029672e80447ff40341fe200d33cd2009ba8e8078083c374c9527812fc171011381d194512139ee80081081050614b39740223ffa021a0ff100820d79b0204dd474083c042000000030742c6186d6841adda1
private def o71q11x79 : List Note := unpackNotes 27 588 92 26 580 582 0xca287c4f7278d29025013751d0f041c2a800dd45cec620b17180812809ba8e8f869a824000000300d341222fd805414b39740223ffa3123b4c9c289e15a012026ea3a121e591c8000000c034101ad68c4e2ac56c401d19450139ee800108105014b39740223ffa1594155a584bf05c4054101e44c003211fb118024103a328a02139ee800641a889500482088fff0000000c082c6186d6841adda1
private def o71q11x80 : List Note := unpackNotes 23 588 92 26 580 582 0x65143e27b93c6948128111ffd07814d3c3006ea2e7631058b8c04094088ffe87c19f98600000018069a09117ec02a03a328a0273dd0128bbb590144f0ad0090223ffa010ebd68000000c034101ad68c361d5826400f226019175cbdc2637b704401d19450139ee80374c4472c12fc1710210407913000c80f6ec800d06418ec6ad6841a9da5
private def o71q11x81 : List Note := unpackNotes 19 588 92 25 581 582 0xcbd2461ee4f1a5204a07465143c14d3c3006ea7c99020b1718081281d19451f0cfcc30000000c034d1cd6a6002a1d5826401e44c0427d87680a27856804860e8ca2810ebd68000000c034148bead00012089249e6023dc6570088e76fa163ab04c803c8980262f40d5ae980319dd5
private def o71q11x82 : List Note := unpackNotes 18 588 92 25 580 69 0x15e9230f7278d29025283a328a1433f30a006c4f93204162e301025283a328a1443af5a000000300d8835aef801528eac132140f22600aa9c8f60a2785680481d1945121ad77e000000301509249e607b8cae000c5a801d5826401e44c00ab468ce980319dd5
private def o71q11x83 : List Note := unpackNotes 17 588 92 25 580 70 0x32f49187b93c6948128a0791300780f6ec800db4f93204162e301025140f22601705dced0000000c034506b5df002a289249e60a3dc65708975d7f0289e15a01203c8980035aefc000000602a08d1568486e37d401212493cc0f7195c012a098e980319dd5
private def o71q11x84 : List Note := unpackNotes 14 588 92 25 581 70 0x196436eedc9e34a4094512493cc3c07b764006d2a8bcac0b171808128a2492798982ee768000000601ae95161e40154c7eb7150508d15684513334c144f0ad00909249e62231b14200000030250468ab4012a098e980319dd5
private def o71q11x85 : List Note := unpackNotes 11 588 92 25 581 69 0x6590dbbb7278d2902528468ab43c64b2e9006f5517958162e30102528468ab41c54f699000000300d695161e4015024998e06f378202d6b6b0a27856804a21e7240e980315e01
private def o71q11x86 : List Note := unpackNotes 10 588 92 25 580 69 0x1590dbbb7278d2902528468ab41454f69b006c5517958162e30102528468ab403843f6000000300d0177428015024998e06f378212794916fdcf3c1e09
private def o71q11x87 : List Note := unpackNotes 9 588 92 25 580 69 0x1590dbbb7278d2902528468ab4143843f4006c5517958162e3010250468ab42492790a0000006042049331c0de6f040794916fdcf3c1e09
private def o71q11x88 : List Note := unpackNotes 9 588 92 25 579 69 0xaab69332e4f1a5204a5049331c587087e800dab0e16f42c5c60204a049331c088c9f000000060421a9708c0734ac00794916fdcf3c1e09
private def o71q11x89 : List Note := unpackNotes 8 588 92 25 580 69 0x2aada4ccb93c6948129439a5601609d71980362c385bd0b17180812839a560003c697800000181081e69fb1266fc4efdcf3c1e0d
private def o71q11x90 : List Note := unpackNotes 7 588 92 25 580 69 0x1540ce8f5c9e34a4094a0f34fd8b04eb8cc01b177c6b5858b8c040940f34fd89190c18000000181280eecf2fdcf3c1e0d
private def o71q11x91 : List Note := unpackNotes 5 64 92 25 580 68 0xa819d1eb93c69489283cd3f602917a35880cdc046ba0b1717e9300eecf2fdcf3c10e86
private def o71q11x92 : List Note := unpackNotes 4 588 93 25 580 68 0x25033a3d393c694812aa8c571c1060827006a71ef4cd13fd6bde59
private def o71q11x93 : List Note := unpackNotes 4 588 93 25 579 68 0xd2dfd624e4f1a5204a3eb9b6820c104e00d31ef4cd13fd6bde59
private def o71q11x94 : List Note := unpackNotes 4 588 93 25 579 67 0x52dfd624e4f1a5204a3eb9b68121aa8a00d2348f0913fd6bde59
private def o71q11x95 : List Note := unpackNotes 4 588 93 25 579 68 0xd066dca8e4f1a5204a0a4e898121aa8a00d2348f0913fd6bde59
private def o71q11x96 : List Note := unpackNotes 4 588 93 24 579 67 0x50cdb951c9e34a4094293a2606b0a250069e8f8c913fd6bde59
private def o71q11x97 : List Note := unpackNotes 4 588 93 23 579 67 0x519b72a393c6948128a4e8981c876b0034a0c6d113fd6bde59
private def o71q11x98 : List Note := unpackNotes 4 588 93 23 579 68 0xd6d8258393c6948128aa441c1c876b0034a0c6d113fd6bde59
private def o71q11x99 : List Note := unpackNotes 3 64 93 23 580 68 0x96d8258393c694892473ee7020a0c6d113fd6bd0eac
private def o71q11x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00131c9e34a01a2831b444ff5af72c
private def o71q11x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb987278d2806811fee144ff5af72c
private def o71q11x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9746
private def o71q11x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
private def o71q11x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9746
def plan71q11 : List Round := [(10,o71q11x0),(61,o71q11x1),(119,o71q11x2),(348,o71q11x3),(543,o71q11x4),(1166,o71q11x5),(2947,o71q11x6),(3848,o71q11x7),(7809,o71q11x8),(11774,o71q11x9),(14245,o71q11x10),(20332,o71q11x11),(32877,o71q11x12),(50489,o71q11x13),(57691,o71q11x14),(83963,o71q11x15),(105882,o71q11x16),(118326,o71q11x17),(162292,o71q11x18),(197743,o71q11x19),(261426,o71q11x20),(368872,o71q11x21),(433585,o71q11x22),(468962,o71q11x23),(546165,o71q11x24),(588159,o71q11x25),(679364,o71q11x26),(1083936,o71q11x27),(1227083,o71q11x28),(1467814,o71q11x29),(1555421,o71q11x30),(2053685,o71q11x31),(2166190,o71q11x32),(2531555,o71q11x33),(2941299,o71q11x34),(3240818,o71q11x35),(3732271,o71q11x36),(4277607,o71q11x37),(4472013,o71q11x38),(5545264,o71q11x39),(5781200,o71q11x40),(6275577,o71q11x41),(6534330,o71q11x42),(8258831,o71q11x43),(10304056,o71q11x44),(11063491,o71q11x45),(11458577,o71q11x46),(12280398,o71q11x47),(13595036,o71q11x48),(14055844,o71q11x49),(16538025,o71q11x50),(18176960,o71q11x51),(19934794,o71q11x52),(21817143,o71q11x53),(22473252,o71q11x54),(24530581,o71q11x55),(25978498,o71q11x56),(26726033,o71q11x57),(30708545,o71q11x58),(37011975,o71q11x59),(38978966,o71q11x60),(39991354,o71q11x61),(42075163,o71q11x62),(50015053,o71q11x63),(53741324,o71q11x64),(60409697,o71q11x65),(61814515,o71q11x66),(64697512,o71q11x67),(69209634,o71q11x68),(75588028,o71q11x69),(80653661,o71q11x70),(85969737,o71q11x71),(89656928,o71q11x72),(95408521,o71q11x73),(103502487,o71q11x74),(107737340,o71q11x75),(116595554,o71q11x76),(128423603,o71q11x77),(130893217,o71q11x78),(143779788,o71q11x79),(146467188,o71q11x80),(154755766,o71q11x81),(160473625,o71q11x82),(169345680,o71q11x83),(181741270,o71q11x84),(188188231,o71q11x85),(191475284,o71q11x86),(198178383,o71q11x87),(219346552,o71q11x88),(234371394,o71q11x89),(242166869,o71q11x90),(258339575,o71q11x91),(266723142,o71q11x92),(279679019,o71q11x93),(307000902,o71q11x94),(311742141,o71q11x95),(356925699,o71q11x96),(373025107,o71q11x97),(401060175,o71q11x98),(418622279,o71q11x99),(436754938,o71q11x100),(442928057,o71q11x101),(461840496,o71q11x102),(494699149,o71q11x103),(515237580,o71q11x104),(536408990,o71q11x105),(543609010,o71q11x106),(565644440,o71q11x107),(588343089,o71q11x108),(603850478,o71q11x109),(611718133,o71q11x110),(660550758,o71q11x111),(703429984,o71q11x112),(712250315,o71q11x113),(730139562,o71q11x114),(757602647,o71q11x115),(785833279,o71q11x116),(795416501,o71q11x117),(854769496,o71q11x118),(875272801,o71q11x119),(906716613,o71q11x120),(949950439,o71q11x121),(1006145595,o71q11x122),(1052867449,o71q11x123),(1113536148,o71q11x124),(1163928766,o71q11x125),(1202831123,o71q11x126),(1242700611,o71q11x127),(1269825410,o71q11x128),(1325404700,o71q11x129),(1368271485,o71q11x130),(1397421386,o71q11x131)]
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
private def o6q12x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q12x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q12x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec0be8a185040a08141158213aee1b2000143000000001830500108ba8281
private def o6q12x3 : List Note := unpackNotes 36 582 70 71 583 582 0x9c086b5831b42860100200400801048109d7393a4005e000000a180001209544590201818050c080200802008020080200802ca2ea08281
private def o6q12x4 : List Note := unpackNotes 42 582 71 72 584 582 0xf80869a0206a804004120213ac7abf14e031a0014180000004827514800bc00018001418000120954b264080603005060401004010040100401004015085d410281
private def o6q12x5 : List Note := unpackNotes 44 582 72 73 584 582 0x60203c6da749d68906b601aa001209d44771120dac0028180000030048275124a40002f00003002818000120964951902008060180080200802008020080200ac20ba820281
private def o6q12x6 : List Note := unpackNotes 44 582 72 74 579 582 0x300f1b441d68906b60140d5000904ea00dc44836b0005030000000184827510a5200017800000c0000904b25546408020180600200802008020080200802e14175040281
private def o6q12x7 : List Note := unpackNotes 44 582 72 75 579 581 0x1500503c407f5a036a00a06a8000601203d71341a00028180003000001214529000003000000140c000120949ba8c82010080281820100804020100804060061274175080281
private def o6q12x8 : List Note := unpackNotes 44 582 72 76 579 582 0x18078da003ad120d6c00a06a8004800c4ea0fd71120dac0005030000300001209d46d2520000032f00000050300002412c9234640802018060020080200802008020080295d05d4100281
private def o6q12x9 : List Note := unpackNotes 44 582 72 76 579 582 0x601e3682f6b44835b00281aa001200313a8c85c44836b000140c0000c00004827523e9480005e00000300002412ca5446408020180600200802008020080200802e2105d4100281
private def o6q12x10 : List Note := unpackNotes 44 582 72 77 579 582 0xc03c6d0b86b4f834d00140d5000030904ea21ab8a70680002818000000018482752504a4005e00000030002818000120954e151902018006000503020080200802008020080200a2320ba8200281
private def o6q12x11 : List Note := unpackNotes 44 582 72 77 579 581 0x5403c41fcd680da800a06a8000180488f971341a0000a060006000000123814a400006000000005030000482528848c820100800a0608040201008040201018006186d05d4200281
private def o6q12x12 : List Note := unpackNotes 44 582 72 78 579 581 0x5403c422f6b406d403540002436f5c4d0006340000a0600000001221f2520000000000140c00012000c4a4c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q12x13 : List Note := unpackNotes 44 582 72 78 579 582 0xc03c6d1b035a7c1a6806a80048275216ae29c0018d0000281800000048275309a5200001978000000050300002412aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q12x14 : List Note := unpackNotes 44 582 72 79 579 582 0xc03c6d1079ad3e0d340354002413a8c02b8a70680018000000482752761290017800000600000a060000482553c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q12x15 : List Note := unpackNotes 44 582 72 79 579 582 0x18078da2f935a241ad800281aa00030048275271971120dac0000a060000000300482753c8d290000bc0000030000a0600004825945451902008060180080200802008020080200b27282ea0800281
private def o6q12x16 : List Note := unpackNotes 44 582 72 79 579 582 0xc03c6d26ddad3e0d3400140d50009000313a9e22b8a70680000a060000000300482754535290017800000030000a0600004825564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q12x17 : List Note := unpackNotes 44 582 72 80 579 581 0x1500f10f026b406d4000a06a800060009113b5c4d068000050300006000000123264948000018000000002818000241293f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q12x18 : List Note := unpackNotes 44 582 72 80 579 581 0x5403c444b1ad01b500d50000919205c4d00018d00000a060000000123f8e9480000000000140c00012000312947128c820100800140c100804020100804020300018618682ea1000281
private def o6q12x19 : List Note := unpackNotes 44 582 72 80 579 581 0x1500f119116b400018da800140d5000091fb55c4d06800005030000000000312470a9480000000000140c000120003129617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q12x20 : List Note := unpackNotes 44 582 72 81 579 582 0x18078da3f4ed6890000c6b6000281aa001209d48dcd711200018dac000028180000004827530bb4a400000032f00000002818000120964ed991902008060180080200802008020080200a74620ba82000281
private def o6q12x21 : List Note := unpackNotes 44 582 72 81 579 582 0xc03c6d23646b4f834d00d5000904ea6152b8a7068000028180001800000482753b624a4005e00000003000028180001209553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q12x22 : List Note := unpackNotes 44 582 72 82 579 582 0x18078da309a6b44835b0000a06a800000c2413a8ed4171120dac0000140c00000000061209d49d0a9480005e00000030000140c0000904b26ed2464080201806002008020080200802008028247417504000281
private def o6q12x23 : List Note := unpackNotes 44 582 72 82 579 581 0x1500f10ed05ad01b50000a06a800000c0244e735c4d0680000140c000060000001237672520000000c00000000a060000904a504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q12x24 : List Note := unpackNotes 44 582 72 82 579 582 0x18078da4e636b44835b0000a06a800000c2413a9baf171120dac0000140c00000300001209d5048094800000032f0000000140c0000904b28ce546408020180600200802008020080200802a41b417504000281
private def o6q12x25 : List Note := unpackNotes 44 582 72 82 579 581 0x5403c46ead6b406d4035400024822e5c4d000063400000a060000000124670a520000000c00000000a060000904a5482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q12x26 : List Note := unpackNotes 44 582 72 82 579 582 0xc03c6d410fb5a7c1a6806a800482754667ae29c1a000005030000180000048275520a2520000019780000000050300002412aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q12x27 : List Note := unpackNotes 44 582 72 83 579 582 0x18078da466035a241ad8000281aa0000018482752900971120dac00000a0600001800000482752c2c9290000bc000000300000a06000048259330791902008060180080200802008020080200a8b6482ea08000281
private def o6q12x28 : List Note := unpackNotes 44 582 72 83 579 581 0x5403c451f9b5a036a01aa000122c28171341a000002818000060000001233069290000000300000000140c00012094a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q12x29 : List Note := unpackNotes 44 582 72 83 579 582 0xc03c6d2c245ad3e0d34000140d500001802413a99810b8a706800000a060000180000048275516ad2900000065e000000000a060000482555c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q12x30 : List Note := unpackNotes 44 582 72 83 579 582 0xc03c6d32fe5ad3e0d34000140d500001802413aa8b32b8a70680018000000482755c2b929001780000006000000a060000482556e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q12x31 : List Note := unpackNotes 44 582 72 84 579 582 0xc03c6d28b14d69f069a01aa001209d4b84e2e29c1a00000140c00000006000482753720894800bc0000001800000140c0000904aa74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q12x32 : List Note := unpackNotes 44 582 72 84 579 581 0x1500f11708d6b406d40354000246e3c971341a00060000000123a6ae94800000180000000002818000241294d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q12x33 : List Note := unpackNotes 44 582 72 84 579 581 0x5403c46e38dad01b500d5000091d3455c4d000018d000000a060000000124d21c94800000000000140c0001200003129515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q12x34 : List Note := unpackNotes 44 582 72 84 579 582 0xc03c6d3a66cd69f069a01aa001209d5347eae29c000063400000281800000048275515ba94800000197800000000140c0000904aabe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q12x35 : List Note := unpackNotes 44 582 72 84 579 582 0x601e36a68ee6b44835b00d5000904eaa2b2d71120dac00000503000006000001209d57c5325200017800000030000050300002412cb73c946408020180600200802008020080200802f373105d410000281
private def o6q12x36 : List Note := unpackNotes 44 582 72 85 579 582 0xc03c6d28abc6b4f834d0000140d500000600904ea5f128b8a70680000028180000000030048275373c54a4005e000000003000002818000120954f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q12x37 : List Note := unpackNotes 44 582 72 85 579 582 0x180000a078da5f108d68906b60000281aa001209d4dcec971120dac00000281800000000018482753cdc54a40002f00000003000002818000120965185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q12x38 : List Note := unpackNotes 44 582 72 85 579 581 0x540000503c46e746d680da80000a06a80000018048f36cd71341a000000a0600000600000012461714a400000003000000000503000048252a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q12x39 : List Note := unpackNotes 44 582 72 85 579 582 0xc0000503c6d3cda36b4f834d0000140d500000600904ea8c2beb8a706800000281800001800000482755054e4a400000065e00000000028180001209554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q12x40 : List Note := unpackNotes 44 582 72 85 579 582 0x180000a078da8c29ed68906b60000281aa00000061209d5414f171120dac000002818000018000004827553fb84a40002f00000003000002818000120965a08e91902008060180080200802008020080200b649120ba820000281
private def o6q12x41 : List Note := unpackNotes 44 582 72 85 579 582 0x18078daa0a58d68906b60000281aa00000061209d54fe9971120dac0000028180000000001848275682364a40002f0000018000120965b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q12x42 : List Note := unpackNotes 44 582 72 85 579 582 0xc0000503c6d53f966b4f834d0000140d5000904ead0446b8a706800000281800000000018482756c91b4a4005e000000003000002818000120955d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q12x43 : List Note := unpackNotes 44 582 72 86 579 582 0x18078da682156b448000031ad8000050354002413a9b242171120dac00000140c000000000061209d4ebb509480005e0000000300000140c0000904b27ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q12x44 : List Note := unpackNotes 44 582 72 86 579 582 0x601e369b23e9ad1200000c6b60000140d5000904ea75d955c44836b000000503000000000018482753d5b425200017800000c0000904b29b19a46408020180600200802008020080200802c182a4175040000281
private def o6q12x45 : List Note := unpackNotes 44 582 72 86 579 582 0x18078da75d866b4f834d00000a06a800482753d5aaae29c1a000000503000000000018482754d8cb252002f000000000c0000050300002412ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q12x46 : List Note := unpackNotes 44 582 72 86 579 581 0x2a0000140f11ead19ad01b500000a06a8000000c0249b1845c4d06800000140c0000060000001260c11a52000000180000000000a060000904a59f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q12x47 : List Note := unpackNotes 44 582 72 86 579 581 0x5403c49b1756b406d4035400024c18115c4d00000634000000a0600000001267e2a252000000000000140c0001200000c4a5ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q12x48 : List Note := unpackNotes 44 582 72 86 579 581 0x1500f1306009ad0000018da800005035400024cfc425c4d06800000140c000000000003126b986252000000000000140c0001200000c4a5cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q12x49 : List Note := unpackNotes 44 582 72 87 579 582 0xc03c6d33f0d1ad3e00000634d0000050354002413a9ae5f4b8a70000031a00000028180000004827539a7f529000000065e0000000000a060000482553fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q12x50 : List Note := unpackNotes 44 582 72 87 579 582 0xc03c6d35cbadad3e0d340354002413a9cd3d6b8a70680018000000482753fd40d2900178000000060000000a0600004825541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q12x51 : List Note := unpackNotes 44 582 72 87 579 582 0x18078da734ee35a241ad80000281aa00000300482753fd3c571120dac000000a060000000003004827541fde9290000bc00000003000000a060000482594da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q12x52 : List Note := unpackNotes 44 582 72 87 579 582 0x180000281e369fe9c2d68906b600000a06a8004827541fd9d71120dac000000a06000000000018482754da54d290000bc00000600004825955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q12x53 : List Note := unpackNotes 44 582 72 87 579 582 0x300f1b507f586b4f834d0000050354002413aa6d280b8a7068000000a060000000000184827555572d2900178000000003000000a060000482555d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q12x54 : List Note := unpackNotes 44 582 72 87 579 582 0x18078da9b49935a2400000c6b600000a06a800482755556e171120dac000000a06000000000018482755d97f5290000bc00000003000000a06000048259666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q12x55 : List Note := unpackNotes 44 582 72 87 579 582 0x300f1b5555a96b4f834d0000050354002413aaecbd4b8a7068000000a0600000000030048275666e652900178000000003000000a0600004825569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q12x56 : List Note := unpackNotes 44 582 72 87 579 581 0x1500000503c4bb2edb5a036a00000a06a800000c0012666e1d71341a0000002818000006000000126982fd29000000060000000000140c00012094b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q12x57 : List Note := unpackNotes 44 582 72 87 579 582 0x600000a078daccdbbb5a241ad80000281aa00000018482756982b571120dac000000a0600000180000048275732bbd290000000032f000000000a0600004825979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q12x58 : List Note := unpackNotes 45 582 90 90 584 582 0xfb1960507658141b34dab960505e58141996d0d304ea0000569f069a000001400000354000000c01209d43995ba80000e29c1a00000005000000c0000006000001209d43cfc028000052002f0000000000c0000005000000c0000904aa1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q12x59 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd8a58141b960506650732b3900002b406d4000000d500009079f7bd00001c4d0680000001400000300000018000000483ebd40800005200000001800000000000a0000018000241291205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q12x60 : List Note := unpackNotes 45 582 90 90 579 581 0x258141d960506cd8a58141b96050665079f78100002b406d4000000d50000907d7a3900001c4d0000006340000000a0000018000000048481694800005200000000000001400000300004800000312915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q12x61 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b362960506e581419941f5e7f40000ad00000018da8000005000000d5000090902ce100001c4d068000000140000030000000000000c4856e2b4800005200000000000001400000300004800000312916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q12x62 : List Note := unpackNotes 45 582 90 90 579 581 0x960506658141b362960505e58141994240b2940000ad01b5000000a000001aa000000001890adc52100001c4d068000000140000030000000000000c485b80ca800005200000000000001400000300004800000312917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q12x63 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ccb0283669a960505e58141996d15b89ca0000569f000000634d000000a000001aa001209d45b80a680000e29c0000018d0000000280000060000001209d45de13280000520000000197800000000005000000c0000904aa3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q12x64 : List Note := unpackNotes 45 582 90 90 579 581 0x960506658141b362960505e581419942dc04440000ad00000018da8000005000000d5000090bbc21d00001c4d0000006340000000a000001800000004862c57c800005200000001800000000000a0000018000241291d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q12x65 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb0283669a960506e58141996d17783c20000569f069a0000006a8004827518b1562000038a7068000000060000001209d475690e80000520000000197800000000005000000c0000904aa3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q12x66 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34b4b028372c0a0ccb68c58a7500002b44835b000000a000001aa000000600904ea3ab4754000071120dac000000140000030000001800000482751f8a19a00001480005e0000000030000001400000300002412c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q12x67 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd2d2c0a0bcb028332da3ab46540000ad120d6c0000028000006a80000000c2413a8fc508500001c44836b00000005000000c0000000000061209d48dcfd68000052000178000000000300002412c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q12x68 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b362960506e581419943f141240000ad01b5000000a000001aa0000000300911b9f6500001c4d0680000001400000300000000c0000048911c148000052000000000c0000000000a00000180002412925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q12x69 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b34b4b0282f2c0a0ccb691b9f2500002b44835b000000a000001aa0012000000c4ea488df84000071120dac0000001400000300000000c00004827525f829a00001480000000032f0000000001400000300002412c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q12x70 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ccb0283669a960505e58141996d2446f420000569f069a000001400000354000000061209d497e08280000e29c1a00000005000000c0000006000001209d4a278428000052002f0000000000c0000005000000c0000904aa58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q12x71 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b34b4b0282f2c0a0ccb692fc0c500002b44835b000000a000001aa000000030904ea513c0f4000071120dac000000140000030000000000018482752c5c5ba00001480005e0000000030000001400000300002412c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q12x72 : List Note := unpackNotes 45 582 90 90 579 582 0x1e960507658141b34d4b0282f2c0a0ccb6944effd00002b4f834d000000a000001aa001209d4b1714880000e29c1a00000005000000c0000000000c01209d4bd55ae8000052002f0000000000c0000005000000c0000904aa64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q12x73 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b362960505e5814199458b89540000ad01b5000000a000001aa0000006000917aab1500001c4d068000000140000030000001800000048c9d070800005200000001800000000000a000001800024129349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q12x74 : List Note := unpackNotes 45 582 90 90 579 582 0xf4b0283b2c0a0d9a6a58141b96050665b4bd556c800015a7c1a68000005000000d5000000300482753274132000038a7068000000060000001209d4d2784c80000520000000197800000000005000000c0000904aa6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q12x75 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34b4b0282f2c0a0ccb6993a05900002b44835b000000a000001aa000000600904ea693c144000071120dac0000001400000300000018000004827537fe32200001480005e0000000030000001400000300002412c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q12x76 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb0283669a960506e58141996d349e02a0000569f069a000001400000354000000c01209d4dff8a480000e29c1a00000005000000c0000000000c01209d4f2f8f28000052002f0000000000c0000005000000c0000904aa7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q12x77 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9a5a58141796050665b4dff884800015a241ad8000005000000d5000904ea797c664000071120dac000000140000030000000000018482753f3a7ba00001480005e0000000030000001400000300002412ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q12x78 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b362960505e58141994797c5740000ad01b5000000a000001aa000000030091f9d39500001c4d06800000014000003000000180000004911b5608000052000000000c0000000000a0000018000241294b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q12x79 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b34b4b0282f2c0a0ccb69f9d35500002b44835b000000a000001aa000000030904ea88da9e4000071120dac0000001400000300000000c0000482754b5e65200001480000000032f0000000001400000300002412ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q12x80 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb0283669a960505e58141996d446d4720000569f069a000001400000354000000061209d52d797080000e29c1a00000005000000c0000006000001209d53345b88000052002f0000000000c0000005000000c0000904aaa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q12x81 : List Note := unpackNotes 45 582 90 90 579 582 0x12960506658141b34b4b0282f2c0a0ccb6a5af2a100002b44835b000000a000001aa000000030904ea99a2ca4000071120dac00000014000003000000000001848275546183a00001480005e0000000030000001400000300002412caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q12x82 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b362960506e5814199499a2bb40000ad01b5000000a000001aa000000030092a30bd500001c4d06800000014000003000000180000004957d5148000052000000000c0000000000a0000018000241295ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q12x83 : List Note := unpackNotes 45 582 90 90 579 582 0x3d2c0a0ecb0283669a960505e58141996d546172a0000569f069a000001400000354000000c01209d557d4f080000e29c1a00000005000000c0000006000001209d56b4a3280000520000000197800000000005000000c0000904aabc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q12x84 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b34b4b0282f2c0a0ccb6aafa9a100002b44835b000000a000001aa000000030904eab5a5074000071120dac000000140000030000001800000482755e2d9a200001480005e0000000030000001400000300002412cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q12x85 : List Note := unpackNotes 44 582 90 90 580 582 0x1e960507658141b34d4b0282f2c0a0ccb6ad693dd00002b4f834d000000a000001aa000000600904eabc5b2240000714e0d0000000280000060060e8948183a24e0000001802413ab1b145900000a4005e000000000182536e8a00000184a6dcfc000904aad551bd400001902018000003060b6e340000030260b6e1c0401004bb71b280976e3630100401077dc5a020efb8ac067738bc500000175
private def o6q12x86 : List Note := unpackNotes 44 582 90 90 579 581 0x960507658141b362960506e58141994bc5b1340000ad01b5000000a000001aa0000006000931b141100001c4d06800000014000003000000182536e82094db9f8000126aa8dca0000148000000060c16dc48305b70e0002edc6d200000185db8d8c0012093e858d1000006410e99a3e0402824b544000003050496a58100805601ff4815807fce04022d0be640868d2a30272721e4096dd52100000175
private def o6q12x87 : List Note := unpackNotes 43 582 90 90 580 581 0x4b0283b2c0a0d9b14b028372c0a0cca63627aa00005680da8000001aa000126aa8d3a0000389a60b6e1468c16dc38000000a000001802edc6ca0bb71b18000127d0b18200001481d3347c010496a684125a960005807fda0000018b00ff9c005a17cc892c1ebaa24c723fa400001904b5a0d781079a7ee059e3aec800000609aaa2c702352e11c08734ac1032e60d0c890824998f02681613c08d35d5f02a315c7408ab467d00000175
private def o6q12x88 : List Note := unpackNotes 38 582 90 91 580 582 0x124b0283b2c0a0d9a592c0a0dcb028332da6aa8cc20000568906b60000006a800482753738b5d00001c4490a92b68dac681613c03a668d800000600824b53410496a58001209c598616b40000290681613c069aeaf828c571d2b14871d302d6835e00f34fdc19e3aec80000060d5516380d4b84700e69582073068644ab2bdfd9640000192410d35d5f019450b8f20000019208b5a0d78081e69fb80c9a780891a0c92d0d8f120c985d13500000179
private def o6q12x89 : List Note := unpackNotes 33 583 90 92 581 582 0x1e258141d960506c69a258141b96050652da3738b2100002b4f81a6800000195004125a9a122092d4b09d497409ba000038a70d3c044868340b09e01a6bab6000001828c571d05eebb2908a26eab003cd3f7033c75d50913fad8784d26ff0fd900000a418681613c07d736d40433b42ca363bacb7f00d35d5f191462b8e87a473cf14c0000031201e69fb868cf1d7541c329ea961248e3f6aa4000019120a42f46b240000031a0834d757c06225717ca000002d1
private def o6q12x90 : List Note := unpackNotes 30 583 90 26 581 582 0x249605074b0283634b258141b2c0a0ca5b4e267c7000015a242f46b106b60f4e5f80000032a0d35d5e0a315c704959d9c109c55922c500000e22469e02206ce293527013b5b61000000c1f5cdb414fa71c075bc68a034d757828c571c073cf1584bac9de24000002902293527004149d130082b7ca2010d0c9f6164ed6d8c347d736d0389c5975000000c4834d757828c571c021c9ad242418bf5053c00000ce9
private def o6q12x91 : List Note := unpackNotes 30 583 93 28 583 581 0x4f7a6ee169c33b14ca9062a5dc04b0283636216c2d7312c0a0ca50ac915b0000015a034f011036a0aa34f900000019501a6babc0518ae38039e78ac24327786c00000389a0f98b640d01a193ec04ed6d84000000603eb9b68a8a7d38e078cee9ebc01a6babc0518ae3801c9ad242434d43b000000148206864fb020293a2602240d54cf024213b5b63020fae6da020272693000000189081a6babc08518ae380813280a42420ed4906000000ce9
private def o6q12x92 : List Note := unpackNotes 25 583 64 28 580 70 0xea173e59d873b8b3149e02601e609b0948d1a685b0b5cc26c252312da416daf6563e090d545001a682a8d3e404a8a0fae6da000a29f4e3800123a5565f00136923037d8e0f81ac28940068a06864fb000a0293a2801422540984002f26b423560024507d736d001514fa71c000b19811be8009365125d0f8504a4418209c0068052744c0048486aa1808d03eb9b6800906b0a25001a076a4830669
private def o6q12x93 : List Note := unpackNotes 22 583 64 28 581 582 0x1142e7cb3b0e77166292404c03cc1361291a34b090745f84d84a4625a47972c84ac24121aa8a003570395e37009500a4e8980012a04c200035a11ab0013091032508e00358512800d04215e6800b80aa441404c860973400098a2193dc0048052744c00444a81308002c5c9bd920024d89d6bed6092504052744c00040d6144a0034105102290669
private def o6q12x94 : List Note := unpackNotes 19 584 64 28 581 581 0x250b9f2cec39dc5985204d9a6404d84a4686c432c3742136129184a22064922b006b0a25000d880a1064c04540293a260004a81308000b937b2400262466946238040721dac001a101b5fb1800202a91050104304b9a0005884cc85400240293a2600244a813080018afc4ea400251372b3fc1e9d
private def o6q12x95 : List Note := unpackNotes 19 584 64 28 579 70 0x8a173e59d873b8b30a4904d9a6404d84a4686960c46eed09b0948c25a46de38e0ac240d6144a001ab83f4d93804545015488380050c12e680005109990a8004a2394e7ae3800721dac001a0bb5f5e0000b2974301025d23440006fd9b9c002402a9107000304b9a00007b59bd400242a107481e9d
private def o6q12x96 : List Note := unpackNotes 19 584 64 28 579 69 0x250b9f2cec39dc5985250607ff404d84a4686c41d4741a136129184a51ca73c82b0a0390ed6000d880cd48c80454a02a91070014304b9a000287b59bd40024a43900aa3800cae8f8001a0403a7d0000b2974301025d23440006666f1c002402a9107000304b9a000052537e400241d7232c1e9d
private def o6q12x97 : List Note := unpackNotes 17 584 64 28 580 69 0x250b9f2cec39dc5985250b28c7204d84a4686c431ca612136129184a521c80462b0a065747c000d88274b1bc0454a02a91070014304b9a0002852537e40024a46566503824055ab5000440b2974301025d23440003d60b2c002402a91070024195d1f00034106a48a1e9d
private def o6q12x98 : List Note := unpackNotes 15 584 64 28 580 70 0x2285cf96761cee2cc29242ca31c81361291a1a584ea1f6c26c252309651f29aaf2b05032ba3e0006a603ea4fc0115141652e8a001425d234400141eb05960012690466c88e0903ea4fc0115481c876b000681652e8a000195d1f000340b2d95c1e9d
private def o6q12x99 : List Note := unpackNotes 12 584 64 27 580 70 0x1d703d6bd61cee2cc293c02fd8e826c2523434d13a87db09b0948c25854f96021589879d71680068a07d49f8022a885345b200031083fc001caa1574400249d9129de86c4a909a459200220b2d95c1e9d
private def o6q12x100 : List Note := unpackNotes 11 584 64 27 580 69 0x11703d6bd61cee2cc294805fb1d04d84a4686ac2ca067426c2523097296ca394ac1879d7168006944e5f0b0045406774e4000801de0000e4409f2600129987858546c6a02ad31e1e9d
private def o6q12x101 : List Note := unpackNotes 10 584 64 27 580 69 0x4b81eb5eb0e7716614940e16f8026c252343621bdce86136129184a94e2b7705601d95254003411f79dc022a033ba72000400ef000031f3e9ed00092cc3a99a254d1
private def o6q12x102 : List Note := unpackNotes 10 584 64 27 579 69 0x9703d6bd61cee2cc29285adabc04d84a4686c4571036c26c2523094aac02210ac02250b08006807d3f74045406774e4000801de00002ed20aa00123bd400a54d1
private def o6q12x103 : List Note := unpackNotes 10 584 64 27 579 69 0x11703d6bd61cee2cc29485adabc04d84a4686ac3a5bfa426c252309629da802cac02250b0800682f21228045406a920600046b5670002077ec6001234a6f1854d1
private def o6q12x104 : List Note := unpackNotes 10 584 64 27 579 69 0x9703d6bd61cee2cc292873b45604d84a4686c446c8c7426c2523094aa3de694ac036144200068097e23c045406a920600046b5670001a4185e0012318bbe454d1
private def o6q12x105 : List Note := unpackNotes 9 584 64 27 580 69 0x25c0f5af5873b8b30a4a33065241361291a1b11cbed0309b0948c252ae7de982b121aa67c4048406a920600046b56700004284920012267f1fe54d1
private def o6q12x106 : List Note := unpackNotes 9 584 64 27 579 69 0x6b81eb5eb0e7716614a4660ca4826c252343562c5d31a136129184b1566b9ba56052d1ef804843044e7a0001233ac00008f825800121feee8854d1
private def o6q12x107 : List Note := unpackNotes 9 584 64 27 579 69 0xcb551330b0e7716614ac4fa08d826c252343522c5d31a136129184ad5c06a165603c65d880484250edc200054c10400012e13be00121feee8854d1
private def o6q12x108 : List Note := unpackNotes 8 584 64 27 580 69 0xd6aa266161cee2cc29489f411b04d84a4686ac0582d4c26c252309628e717b8ac4915feba0125051ae1880016ba8b400120b2104e54d1
private def o6q12x109 : List Note := unpackNotes 8 584 64 27 579 69 0x2ac4a1762c39dc5985270b9678609b0948d0d280b05a984d84a4612b53e29a3158115feba012501f59b6800067de3200120b2104e54d1
private def o6q12x110 : List Note := unpackNotes 6 584 64 27 580 69 0x96250bb161cee2cc2989920cdf04d84a46868ca02f62c26c2523094b383a951950a407d66da00487e213454d9
private def o6q12x111 : List Note := unpackNotes 5 7 64 27 580 4 0x217018bb5873b8b30a115fb87d04d84a46863280bd8b09b0948c24939253d2950b000261e12a6c
private def o6q12x112 : List Note := unpackNotes 4 8 28 27 580 68 0x1ab575c7f867629828a5557898258141a0c280bd8b12c0a0c124e4e130c00000a882
private def o6q12x113 : List Note := unpackNotes 4 8 28 27 579 68 0x6a7f78dbe19d8a60a07f7ff104b02834185017b1625814182464e130c00000a882
private def o6q12x114 : List Note := unpackNotes 4 8 28 27 579 67 0x2a7f78dbe19d8a60a07f7ff104b02834184808a9225814182460d9aca00000a882
private def o6q12x115 : List Note := unpackNotes 4 8 28 27 579 67 0x2a7f78dbe19d8a60a07f7ff104b02834183cf013a2581418245b4d61e00000a882
private def o6q12x116 : List Note := unpackNotes 4 8 28 27 579 68 0x69f195bde19d8a60a0388e6204b02834183cf013a2581418245b4d61e00000a882
private def o6q12x117 : List Note := unpackNotes 4 8 28 27 579 67 0x29f195bde19d8a60a0388e6204b02834182b8577e258141824529814000000a882
private def o6q12x118 : List Note := unpackNotes 4 8 28 27 579 67 0x29f195bde19d8a60a0388e6204b02834180f9775225814182444a112a00000a882
private def o6q12x119 : List Note := unpackNotes 4 8 28 27 579 68 0x49f195bde19d8a60a0855cc304b028341835fea5a25814182444a112a00000a882
private def o6q12x120 : List Note := unpackNotes 4 8 28 27 579 68 0x69460a39e19d8a60a02f970104b028341835fea5a25814182444a112a00000a882
private def o6q12x121 : List Note := unpackNotes 4 8 28 26 579 67 0x2a8c1473c33b14c140be5c0412c0a0d060ff466a12c0a0c1219ad59200000a882
private def o6q12x122 : List Note := unpackNotes 4 8 28 26 579 68 0x4a8c1473c33b14c14230c1a212c0a0d060731f3312c0a0c1219ad59200000a882
private def o6q12x123 : List Note := unpackNotes 4 8 28 25 579 68 0x6bfb51cb86762982868958504b0283418398f9989605060919ad59200000a882
private def o6q12x124 : List Note := unpackNotes 4 8 28 25 579 68 0x6939866d8676298283e0581c4b0283418398f9989605060919ad59200000a882
private def o6q12x125 : List Note := unpackNotes 4 8 28 25 579 68 0x4939866d8676298282730cd44b028341867390289605060919ad59200000a882
private def o6q12x126 : List Note := unpackNotes 3 8 64 25 580 68 0x4939866cc39dc598289b59a9d808c19ad59201a882
private def o6q12x127 : List Note := unpackNotes 3 8 64 25 579 67 0x52730cd9873b8b305095c422808c15b289c01a882
private def o6q12x128 : List Note := unpackNotes 3 8 64 24 579 67 0xa9cc33661cee2cc142a43d040460d8af9801a882
private def o6q12x129 : List Note := unpackNotes 3 8 64 24 579 67 0xa9cc33661cee2cc14111b7dc0460740e4e01a882
private def o6q12x130 : List Note := unpackNotes 2 8 64 24 580 2 0x12730cd9873b8b305092fa05601a69a
private def o6q12x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638cc33b1f2ae
def plan6q12 : List Round := [(10,o6q12x0),(61,o6q12x1),(119,o6q12x2),(348,o6q12x3),(543,o6q12x4),(1166,o6q12x5),(2947,o6q12x6),(3848,o6q12x7),(7809,o6q12x8),(11774,o6q12x9),(14245,o6q12x10),(20332,o6q12x11),(32877,o6q12x12),(50489,o6q12x13),(57691,o6q12x14),(83963,o6q12x15),(105882,o6q12x16),(118326,o6q12x17),(162292,o6q12x18),(197743,o6q12x19),(261426,o6q12x20),(368872,o6q12x21),(433585,o6q12x22),(468962,o6q12x23),(546165,o6q12x24),(588159,o6q12x25),(679364,o6q12x26),(1083936,o6q12x27),(1227083,o6q12x28),(1467814,o6q12x29),(1555421,o6q12x30),(2053685,o6q12x31),(2166190,o6q12x32),(2531555,o6q12x33),(2941299,o6q12x34),(3240818,o6q12x35),(3732271,o6q12x36),(4277607,o6q12x37),(4472013,o6q12x38),(5545264,o6q12x39),(5781200,o6q12x40),(6275577,o6q12x41),(6534330,o6q12x42),(8258831,o6q12x43),(10304056,o6q12x44),(11063491,o6q12x45),(11458577,o6q12x46),(12280398,o6q12x47),(13595036,o6q12x48),(14055844,o6q12x49),(16538025,o6q12x50),(18176960,o6q12x51),(19934794,o6q12x52),(21817143,o6q12x53),(22473252,o6q12x54),(24530581,o6q12x55),(25978498,o6q12x56),(26726033,o6q12x57),(30708545,o6q12x58),(37011975,o6q12x59),(38978966,o6q12x60),(39991354,o6q12x61),(42075163,o6q12x62),(50015053,o6q12x63),(53741324,o6q12x64),(60409697,o6q12x65),(61814515,o6q12x66),(64697512,o6q12x67),(69209634,o6q12x68),(75588028,o6q12x69),(80653661,o6q12x70),(85969737,o6q12x71),(89656928,o6q12x72),(95408521,o6q12x73),(103502487,o6q12x74),(107737340,o6q12x75),(116595554,o6q12x76),(128423603,o6q12x77),(130893217,o6q12x78),(143779788,o6q12x79),(146467188,o6q12x80),(154755766,o6q12x81),(160473625,o6q12x82),(169345680,o6q12x83),(181741270,o6q12x84),(188188231,o6q12x85),(191475284,o6q12x86),(198178383,o6q12x87),(219346552,o6q12x88),(234371394,o6q12x89),(242166869,o6q12x90),(258339575,o6q12x91),(266723142,o6q12x92),(279679019,o6q12x93),(307000902,o6q12x94),(311742141,o6q12x95),(356925699,o6q12x96),(373025107,o6q12x97),(401060175,o6q12x98),(418622279,o6q12x99),(436754938,o6q12x100),(442928057,o6q12x101),(461840496,o6q12x102),(494699149,o6q12x103),(515237580,o6q12x104),(536408990,o6q12x105),(543609010,o6q12x106),(565644440,o6q12x107),(588343089,o6q12x108),(603850478,o6q12x109),(611718133,o6q12x110),(660550758,o6q12x111),(703429984,o6q12x112),(712250315,o6q12x113),(730139562,o6q12x114),(757602647,o6q12x115),(785833279,o6q12x116),(795416501,o6q12x117),(854769496,o6q12x118),(875272801,o6q12x119),(906716613,o6q12x120),(949950439,o6q12x121),(1006145595,o6q12x122),(1052867449,o6q12x123),(1113536148,o6q12x124),(1163928766,o6q12x125),(1202831123,o6q12x126),(1242700611,o6q12x127),(1269825410,o6q12x128),(1325404700,o6q12x129),(1368271485,o6q12x130),(1397421386,o6q12x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q12x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q12x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q12x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q12x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q12x4 : List Note := unpackNotes 44 583 72 72 584 582 0xb4067ea468040045e0200200200213e06284140c010010010011ccdabb8800bc06000503000000000e429001780003000281800000088aac8a950401090482008ad282c5
private def o71q12x5 : List Note := unpackNotes 44 583 73 73 584 582 0x2901afd9588040040045e0200200200200200215e1620180239ab49ab40002f00000180140600000e4473880005e001406000000c0000a929244a9400904802bf90ce9
private def o71q12x6 : List Note := unpackNotes 44 584 74 75 584 582 0x1480b83e34855e16200c0117808008008008008008008008008e6aca9ad2000178000000000030390832b40002f0000000500c00000c8018e20481202c940192a22b5843d9d
private def o71q12x7 : List Note := unpackNotes 44 584 75 76 584 579 0x525e509080400400c008008578588028030040040040040040042acdedc880002803000000000000060013f2d200000000000000050060007e2b409024025003250acca8a9d1
private def o71q12x8 : List Note := unpackNotes 44 585 76 77 584 582 0xa4052b72ca11008008008bc042bc2c4006008008008008008008e6ac91694a0000301780000280180000000e4367391000028018178006000000000042220fb1690896009012024a64a229b19
private def o71q12x9 : List Note := unpackNotes 44 585 76 77 584 582 0x290170ff128d4020020022f010010010010010af0b100180200239ab4a7cb480005e00000600000003911ed2940002f00000500300001800000a908c7ce34420048090067e2256b3d
private def o71q12x10 : List Note := unpackNotes 44 585 77 78 584 582 0x5b5e88dc48452b10014006008bc040040040040040040040040040047356709b8a4005e00000000003000140060039127e96900178000000a0030000000018064219929402c940031280d19b294c8371
private def o71q12x11 : List Note := unpackNotes 44 585 77 79 584 579 0x986bc388a40200215e162001400600800800800800800800800855910f8928000a0030000000000001800001bfee29000000000000000a0030000c0023dd2d2009400312803301d55c3a5
private def o71q12x12 : List Note := unpackNotes 44 585 78 79 584 579 0x14eff3c28a40200215e16200140030040040040040040040040042acc2fb0ea00000005000c0000000030000043ed125000140030000000000000006001b6e71480250006250066f4aa88bd9
private def o71q12x13 : List Note := unpackNotes 44 586 78 80 584 582 0x16809e53f9620e8040045f5e00062c4001400300400400400400400400400473564ee73c4800bc00005000c0000000000003390c23b0ea0000c05e000028006000000000064216e89280005000c58480480d358d1d89a629
private def o71q12x14 : List Note := unpackNotes 44 586 79 80 584 582 0x2d01454f8ab2088040045e0200200215e00062c4001400180200200200200239ab3c9b796a0000065e000028003000000000072275f4f12002f00000c00000000008888c0398750440005000604804805382aace2651
private def o71q12x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001521138ba78508400900900661ba32fe675
private def o71q12x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e00000000280030000000060190f10de5a80592800184a03466cb23cdf6a9
private def o71q12x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006002275a2ae8025000184a00cedc66c0b6dd
private def o71q12x18 : List Note := unpackNotes 44 586 80 82 584 579 0x986178622148040042bc2c4000500030040040040040040040040042ac8e278e3d00000000500030000000001800001fc7dfd240000a00060000000000000001800647b64ed004a00030940198d347d61711
private def o71q12x19 : List Note := unpackNotes 44 586 81 82 584 579 0x4eda776d6852010010af0b100014000600800800800800800800800855985fec31500000000500018000000000c000011c268e3d00000000500018000000000003000fdae7f49000028000c250000c1280335ecad69b745
private def o71q12x20 : List Note := unpackNotes 44 586 81 82 584 582 0x1480a745f3a390640200215e2fb10000c010010010010010010010011cd59db36edb10000bc00028000c0000000001c8c2eb618a800000602f0000a000300000000003a1246e7a38f4090161200028000c0901a63bc42f66c791
private def o71q12x21 : List Note := unpackNotes 44 586 82 83 584 582 0xb404dda9b76ba068040045e0200200200215e0000c58800050000c010010010011cd593a234e8f4005e0000600001400030000000000721db0e76d8800bc00000a000180000600000000044546151986220a8012012012ca5a999fa7b9
private def o71q12x22 : List Note := unpackNotes 44 586 82 83 584 582 0xa405048dc1242188040040045e0200200200200200215e1620000c011cd59bb476ed840002f00000000600001400030000072274269d1e80005e0000a00018000000000600005494769f9db5a12801201200adebbdcabe7dd
private def o71q12x23 : List Note := unpackNotes 44 587 83 83 584 579 0x1467468cea418abc2c400028000300400400400400400400400400400018010ab4121682494000000000000c00000000500006006ecdcddb08000000000000140001800006000012939cb27472094009004802bcc6e60c52c11
private def o71q12x24 : List Note := unpackNotes 44 587 83 84 584 582 0x29012906b520ea0855e16200006008bc0400400400400400400400400473564672e8ceb4000001400018178000000000000180e4411f6824940002f00000000000005000060321baf3376c2048024059280001825445621fd6a96ec45
private def o71q12x25 : List Note := unpackNotes 44 587 83 84 584 579 0x4b0b8d617682100800800018010010af0b100005000060080080080080080085594831a9079000000500006000000000000000c00467068ceb40000014000180000000000000822dd049281200900940000c1285663e17871cc79
private def o71q12x26 : List Note := unpackNotes 44 587 84 84 584 582 0x16809984199846815008008bc040042bc0000c58800028000180200200200200200239ab2c2d72c2f100000602f0000000050000300000001c8a413ca41e400000140000d780000c000000000003a1a4667646752034b00480240496d5b76c8baccc5
private def o71q12x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000a8e948039483a81d002401200eecd0ada580ce9
private def o71q12x28 : List Note := unpackNotes 44 587 84 85 584 579 0x4b85a6b85ba0080080080080080080080080080000c0080085780a2d6ea2da200000000006000000000a0000600000cc19ccc24400000000000a0000600000600000003a2c27f2c2ed03a004802401d8663eeedbad1d
private def o71q12x29 : List Note := unpackNotes 44 587 85 85 584 582 0x16809b90acdc8620b4020022f010010010010010010010010010af000019c8b85865c2dd00178000000000030000039145a9ca2da2002f0000000000005000018000018003a1980f8cc244592800006094009004922b4edc584f30d49
private def o71q12x30 : List Note := unpackNotes 44 587 85 85 584 582 0xb404e9aee74d81042010af0000197d880001400006008008008008008008008008008e6acdc83e6e43500178000000000000006039170accb85ba002f0000000000003228b31945b44090049602500000c129a2b90ab99e776d7d
private def o71q12x31 : List Note := unpackNotes 45 587 85 85 584 582 0x5a029a4574d230815008008bc040042bc000062c40000a00003004004004004004004735674d6b3a6c280000180bc0000500001800000000001c8dc8166e4350017800006000000000001d0d2e137970b7406960090048090dcb2d08068242432a9c72dcdbd
private def o71q12x32 : List Note := unpackNotes 45 587 85 85 584 579 0x1515c7a8ae640a804004004004004000060040042cc2d40000a000030040040042bd348969a4650000030000000000280000c0000000074d5b3a6c28000000030000000000001a6e3c73721a80d0024012006e596840344a89b65f544adf1
private def o71q12x33 : List Note := unpackNotes 45 587 86 85 584 579 0x2be2b32f8af40a804004004004004000060040042cc2d40000a0000180200200215ea2b8328ae7400000c0000000000000140000300001348764d23280000000600000001400003000000000d3a68b8e9b0a0340000280000604802400dcb2d0806895b33db2c664e25
private def o71q12x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c0001119268fdc9a46503200000a00001812009012a257d40c24f30530090ca8374b66d24e4d
private def o71q12x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c0021145656515ce8a257d4049e60a601298cb2cb3e00001819002401288ee6283bb3f54e81
private def o71q12x36 : List Note := unpackNotes 46 587 87 86 584 582 0x2d0146177c8c2f48210085b8000065f7200002800003004004004004004004004004004736679b918f373900178000000000000003000001400001b91b9e26373cf4005e0000000000005000006000108be25317c582048025302895f5012798298048659659f000006064d1de9b9b605520eb5
private def o71q12x37 : List Note := unpackNotes 46 587 87 86 584 582 0xa40541553282aba044020020022f010b70b900000300400400400400400473668c2e99185ed0000000c000005000006bc0000000000391e6e1e3cdce40002f000006000000000000005000006a444dcecf1b9e7a045300480240512bea024f304f000006024925a4eda66467eef1
private def o71q12x38 : List Note := unpackNotes 47 587 87 87 584 581 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c00000300000000003a1ae1e36479b9c80dba3d7d18004802402895f50123cc14c0244ac1ace6d2e18f25
private def o71q12x39 : List Note := unpackNotes 47 587 87 87 584 582 0x5a026823ccd047e8020022f010010010010010010bb0000062f400002800003004004736e53fbbca7f84800bc0000000300000000000a00000c0072282a6e505584005e00000000140000180000060000002907e025230bda5c557250280000302a47afa3000900480512bea124ab032a74c9b4f55
private def o71q12x40 : List Note := unpackNotes 47 587 87 87 584 582 0x290136490e6c9234148040040045e02002002002002002002002176391a08e73411fa00017800000000000c000002800003001c8a7f6f94ff090000bc000000000000500000600000180945053bca0ab0802895f517091e60a6012155c940a00000c0a91ebe8c0224b790517d8ca8f89
private def o71q12x41 : List Note := unpackNotes 48 587 88 87 584 582 0xa404ebb5d8ebb628190080085d8bef4000006008008008008008008008008e6dcd923d8d924880005e00000000001c8d04698d047e800000030178000000000000a000006002532b10914ff0911ebe8c018ac2746d8ac26c00a257d4048f305300944c671e86c79754fc9
private def o71q12x42 : List Note := unpackNotes 50 587 88 87 584 582 0xb404f56dd8f56e280d008008bc040040040042fc000018c100000a000006008008008008e6ecebb578ebb64800bc00000c0000028000018000000000391b24671b2491001780000000600000000044456d38a8d047e81123d7d18031584e862b09b002895f50945b2f500000306a9c686149441404942cd62d216d8fed
private def o71q12x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a0000060000000000180002d0d71d51b2491116cbc42a71a185251052311480e0601123d7d18031584e862b09b00a96fe0eedbe36a9821
private def o71q12x44 : List Note := unpackNotes 50 588 88 88 584 582 0x1480983053983058810b1c324000006008bc0400400400400400400400400473864d8cce4d8cfa00017800000000000000c0e43d5b3e3d5b920001780000000001400000c000016875d96c75db2431584e831584d808c512bf2000006116cbc41538d0c149441408920381804447afa3152d934b0dd95b39855
private def o71q12x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e00000600000000000000280000181884a902491eadc900923d7d191818ac27431584d80144afa845b2f50000031538d0c292882869abe0f19f6d1fd891
private def o71q12x46 : List Note := unpackNotes 51 588 89 87 584 579 0x2d7312c6b98aa02a0100100100100100000600400431c32400002800000c010010010c367e2c633f17d000000c00000000002800000c00000000c1822c60c16a0000001400000600000180000000000004a0e99513633e80491ebe8c018ac27431584d80144afa845b2f10a9c686149441404c571f900000180492d1f776b157fc18bd
private def o71q12x47 : List Note := unpackNotes 51 588 89 87 584 579 0xb9a80f1cd40c80a804004004004004000018010010cb0cd00000a00000300400400431dae61f8d731640000030000000000000014000006000033f15319f8be800000001800000001400000600000000125d3d7460c16a01247af9f0000018062b09d0c5613600512bea116cbc42a71a1852510501315c7d401231453aab3c46398f1
private def o71q12x48 : List Note := unpackNotes 51 588 89 87 584 579 0x2ff509c7fa86202a0100100100100100000600400432c33400002800000c010010010c773500639a81d000000c00000000000000500000180000d730bc6b98b2000000006000000000000a00000300000493be9519f8be80491ebe8c018ac27431584d80000050000018512bea116cbc42a71a1852510501315c7d4012316421ab6ca6e9925
private def o71q12x49 : List Note := unpackNotes 52 588 89 88 584 582 0x5a0283fc0641fe0d009008008bc0400400400400432c00000c66800002800000c010010011ce39fea0d8ff50d4005e0000001800000000002800000c000391cd3f98e6a074005e0000000006000000002800000c000351af55e8d7316449f3e9740c6f10ce4e12d2f1ee00911ebe8c00c5613a0c56136000000a0000030512bea08b65e20a9c6861a63afc0c3a09861959
private def o71q12x50 : List Note := unpackNotes 52 588 89 89 584 582 0x2d0126d2b393695b40c4020022f010010010010010010010010cf0000018d1000002800000dce5907f7dc83fc22002f00000000000c000000050000018000721fea058ff50d4005e000000000000030000d41111b71cd40e822d97881538d0cac52510503e7d2e80de219c049a5e3dc01211ebe8c000000a000003062b09d031584d8044d6123e3bd664b598d
private def o71q12x51 : List Note := unpackNotes 52 588 90 89 584 582 0x52025557471555d440859e1a2000000c0117808008008008008008008008008e72c9b4ab626d2b880005e00000000000000300000028000006e441fde7107f8440002f000000000000a00000180006a1fe9e387fa86a0c5613a062b09b0158512bea045b2f102a71a1814944140f9f4ba0378863000000c0934bc7b802423d7d18a9ac933956100ccd9c1
private def o71q12x52 : List Note := unpackNotes 52 588 90 87 584 582 0x520376603c5d9819011008008008bc0433c34400000180200200200200200239cbaaae762aabaa80000000302f00000000000e536951c4da5710000bc00000c000000000000005000000dcb7957c883fc2204e978f700491ebe8cac0c5613a18ac26c00a257d422d97a80000062a71a185251050f9f4ba226b6784e64fe0fd9f5
private def o71q12x53 : List Note := unpackNotes 54 588 90 88 584 582 0xb40599b9fc666e890040045e0200200200200200219e0000063440000140000030040047396bb30062ecc0e800bc00000001800000280000060000000392aab958aaaeaa0000000a000001af000000000018000000d4687ebe26d2b8852510507cfa5d2b1bc43398a528a34adfc370608f5f460062b09d062b09b00144afa822d97a8000006446789648441fe1101d04745982c64fe0f9a0d
private def o71q12x54 : List Note := unpackNotes 55 588 90 88 584 582 0x5202d3062e34c18e8148040040045e020020020020020020020021ae393337398ccdd12000178000000000006000000a000001800e4bb2fe62ecc0e80005e0000000140000030000000000060392aab718aaaeaa00512bf2000001845b2f12f2a71a1829288283e7d2e81bc43384a514687f0dc1823d7d18018ac27454b78928244da57102d0a65b940434513b8691df05a2d
private def o71q12x55 : List Note := unpackNotes 55 588 90 88 584 582 0x2d01732bd71ccaf84074020022fdb0000031ba00000a00000180200200200200200200200239d769830b1a60c84005e000000000000000019c999b96c666e89000000602f000000000000005000000c00725d97af1766074018ac274bcc56136002895f5045b2f5000000c2a71a1829288283e7d2e81bc43384a514687f0dc188bd664845557550532dca0e4e75546df8471a89
private def o71q12x56 : List Note := unpackNotes 59 588 90 88 584 579 0xbcfc0f8f3f05203a010010010000030020021b61ba00000a0000018020020020020021aee6579e3995f28000000000a00000180000000000000060d305e634c1908000003000000000000000ccdc363337448031584e831584d800a257d4116cbc41538d0c14944141f3e9740de218c000003129451a1fc37061dab0b22ecc0e82996e5012ae0552009213e1f708c849f3180000060324244620540124344c2f2734dbc5a91
private def o71q12x57 : List Note := unpackNotes 60 588 90 89 584 582 0xa404faf5363ebd528068040040045e020021d61da000000c010010010010011cf39e7e04c79f82d000000000cbc000000000a0000018000001c8e657763995f280005e00000280000060000006000000000e47f2e511a60c840de219c129451a0fe1b832f11ebe8c0062b09d031584d800512bea045b2f102a71a181494414b55b7c81199ba24386f10ce02423102a0094c750143014cb728092b8154802409f0fb86968ece0179273d9ad5
private def o71q12x58 : List Note := unpackNotes 60 588 90 89 584 582 0xb405205a8e4816a681a8040045e020020020020020020021de0000031e2000005000000c011cf59f5ea3c7d7aa900178000000000c000000a0000018000001c8f3f0063cfc16800bc00000000005000000c000000c00000e404e28f1ccaf941538d0c0a4a20a5e3e7d2e80de218c000003094a28d07f0dc1811ebe8c0062b09d031584d800512bea22239b88991a60c840441bc43380908c40a80243a80a180a65b940495c0aa401204f87dc12993db37f8e261afd
private def o71q12x59 : List Note := unpackNotes 61 588 91 89 584 579 0x1deadc58715b8b1a06af100000280000030040040040040040040040040040000060040043ad205a6e240b54400000000000060000000000050000006007d7a7f0faf552000000000000028000003000000300000005d76b879f82d054e343029288281f3e97406f10ce094a28d07f0dc1811ebe7c0000018018ac2740c5613600144afa811c8efea8732be501106f10c6000000c0908c40a80243a80a180a65b940495c0aa401204f87dc11f93c21210cb7acc626581b2d
private def o71q12x60 : List Note := unpackNotes 64 588 91 90 584 582 0xf32dc06cc5b80dc81abd400000500000060080080080080080080080080080000060040043bcadc57715b8b2200000050000006000000000003000000000902d271205aa20000000000000006000000000a000000c000f31530faf552054e3430149441407cfa5d00de219c094a28d03f86e0c047af9f00000060031584e80c56136000a257d49436482dc50f3f05a01af8bd1a3700de219c745aeb268b8a44e3701d404fc00000180a65b944486829c858b6028f004f87dc08fc9e104a2ea298cd59161b61
private def o71q12x61 : List Note := unpackNotes 66 588 91 90 585 582 0x3fcbbc283177851206a80800000a000000c0080040020010008004002001000800000600200107d96e03462dc06f4000000a000000c0000000000060000000015b8ace2b71644000000a000000c00000000000001800000043c7f6240b5440a9c686029288280f9f4ba01bc4338129451a07f0dc1808f5f460018ac274062b09b0000001400000180a257d4c53305a687d7aa902005253cac100b59817a346e01bc433816bac9a052271b80ea027e000000c0532dca086829c816c051e009f0fb811f93c20624f87c8d4f8989b95
private def o71q12x62 : List Note := unpackNotes 68 588 91 90 585 579 0x8398b162e3162c740d509000001400000180100080040020010008004002001000000c0040021032ef09cc5de14680000014000001800000000000c000000002dc064c5b80de800000140000018000000000000030000000fdf0ec56e2c881538cfc0000018149441407cfa5d00de219c094a28d03f86e0c047afa3000c5613a031584d8002895f5094d62944816a88005253c02016b302f468dc037886702d759340a44e3701d4050c02996e5043414e40b6028f004f87cc000001823f2784044e0f7310faf55202241bc433844a1ed8a0d4f8985bb5
private def o71q12x63 : List Note := unpackNotes 71 588 91 89 585 582 0x2d87bab48ec756920814a2200000500000060045e01000800400200100080040020010008e616c58b0b18b1642000000a000000c0bc0000000000000c0001c97784c62ef0a340000014000001817800000000000000060392dc052c5b80de8000002800000302895f52f116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7d1800c5613a728161bc8adc591013e1f3000000611f93c25e3e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e0750143014cb72843414e46422f7a3111205aa20223834c6f25e00d06f10ce01a4320b10068214cb74800000302111f28a2dcd042dbcd
private def o71q12x64 : List Note := unpackNotes 75 588 91 89 585 581 0x5f8a1d63f143c40a401000846c23a00000500000060040020010008004002001000845dd5a45e3ab49140000014000001800000000000000300000c58af718b1642000000a000000c000000000000000006005de10d8bbc28d000000500000060512bea045b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f460031584e83e61d345b80de809f0f9800000308fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e0750143014cb72843414e4045b415aa2b71634046a2a5b8081013a824797a346e03788671a5aeb26810092ea438ea028602996e501d553a74e5d3179c01
private def o71q12x65 : List Note := unpackNotes 78 588 91 89 585 582 0xb4031b9fc72373fa203a0080045f2b0000018968000014000001801000800400200100080040023993bf1437c7e287a800bc0000002800000300000000000000067275690b8ead2450000000605e000000000000e4c58ab318b1642000000a000000c18ac274bc62b09b000a257d408b65e2054e343029288281f3e97406f10ce094a28d07f0dc19c91e5bd22ef0a340a65ba4000001886829c9796c051e013e1f7047e4f081f3e974002929e02016b305e8d1b80de219c16bac9a0a44e372d4ea22645b80de814cb748000003012e1e4090048209f0fb808402d66463fd0ad8152dc04009d4120bd1a3701bc43382d7593400497521a29667266f0af705c31
private def o71q12x66 : List Note := unpackNotes 82 588 91 89 585 582 0x5201911c21922384d00d0040020011780400213709c800000180100080040020011ccce373f7646e7f540000000032f00000140000018000000000393f1432c7e287a80005e00000280000030000003000000000720110698ead24503788630000006129451a0fe1b832f11ebe8c0062b09d031584d800512bea045b2f102a71a181494414e4fc5fe918b164206f10c6000000c2d759341489c6e5e3a80a180a65b9421a0a720b6028f009f0fb823f27840f9f4ba001494f0100b599a88e29ea2ef0a340de218c00000185aeb2680092ea4ac750143014cb7296a3812924e1d129f804f87dc0402d6607fa15b02a5b808013a82454f26fa516e037a04378863000000604420b984b012820d2625e0f0af705c39
private def o71q12x67 : List Note := unpackNotes 83 588 91 90 585 582 0x80040022f008004002001000800428e09a48000001804f343488e0dc911c2880005e000000000060000007246e7eac8dcfea80005e0000014000001800000000000c0001c8d3ba8f1f8a1ea045b2f101538d0c05251052f0f9f4c2000000c06f10ce04a514681fc3706023d7d180062b09d018ac26c0726913d2475692281f3e9840000018005253c02016b32f17a346e01bc433816bac9a052271b80ea0286014cb72821a0a7205b01478027c3ee7282f2c9462c59081fe855c0000018152dc04004ea092f17a346e01bc433816bac9a00125d480ea0286014cb728238129201d129f8027c3ee4239061e45de146830ff42ae000000c0a96e021609046593c01206f10ce122d75934045201ce70fc1f8bdc7d
private def o71q12x68 : List Note := unpackNotes 85 588 92 89 585 581 0x1a0100000280000018068020010008004002001000800400000600952e5f82ae25f82e200000000000001800012000002800000180492238271223851000000000000014000000c0000000600001e612de2373faa08b65e2054e343029288283021fa4000000c0e68d440402d660fe1b83023d7d1800c5613a062b09b0064b42643f143d434251440a9c68602016b305e8d19800000181bc43382d759341489c6e0750143014cb72843414e416c051e013e1f70f34200875692283fd0ab800000182a5b808013a82417a346e037886705aeb2680092ea40ea028602996e508e04a480e894fc027c3ee0da4fe50c58b2107fa1570000003054b7012255c1f48b2f468dc06f10ce0b5d64d0090c15e28024214cb72810805acc08193c1a04425e810187dbb45c9d
private def o71q12x69 : List Note := unpackNotes 83 588 92 90 585 582 0x12010000001806b60100540100082402004eb53513c25c513c2b448000005000000300dac00000000240000018027525f828e25f82e200017800000000480000050000003009e4911bf18911c28818ac274062b09b01782895f50116cbc4054e34301494424000000c2f2a76a03f943f80402d6607f0dc1808f5f46722825ca446e7f5421a0a7205b01478027c3ee5e23f2794000000c1a128a202a71a180402d6605e8d1b806f10ce05aeb2681489c6e03a80a19c993d1890fc50f508e04a480744a7e009f0fb9782016af000000303fd0ad80a96e020027504817a346e01bc433816bac9a00125d480ea02866a8c0c6643ab49140402d5e000000600c9e0d02022d14ac78513f80ff42b602a5b80815707d205e8d1b806f10ce05aeb268a88d2d090f0ea0286220940f9b343162c7402410193c1a020d1247adc01a08644a910187dbb45cb5
private def o71q12x70 : List Note := unpackNotes 78 588 92 90 585 582 0x3c020069a010000001812db4b58b8bac58b8c14f8000000601a6801500090013a944f083144f0ad4e000000180680000000024004ea05828944bf05c41fc3706023d7d1978031584e80c56136000a257d4045b2f101538d0c0525105091f456720000006013c823d5691223851052271b80ea02865e0a65b9410d053902d80a3c013e1f7023f2794000000c1a128a202a71a180402d6605e8d1b806f10ce72568a0c446e7f54004975203a80a19782996e504702534000000c0744a7e009f0fb80402d6603fd0ad80a96e020027504817a346e01bc4339ca2010f10fc50f5046968480ea02865e0a65b9402016af00000030064f068101168a078513f80ff42b602a5b80815707d205e8d1b806f10ce3a1197f2d743ab4904044b16653460064f06848243682a5004861fe856c054b70101048f29622009041bc433808446937bd9434661ccd
private def o71q12x71 : List Note := unpackNotes 70 588 92 89 582 582 0x9001a58000000604b6ac5c5b62c5c60a24000005000000300d6c00000300a80048009d52b8a9b144f0ad12a63e1e8000001806d6100b5983f86e0c08f5f460031584e818ac26c012372472802755b321144bf05c40805acc17a346e03788672f2d759341489c6e0750143014cb72843414e416c051e013e1f70958178d4000000c027908f55a4488e144013a82417a346e03788672f2d7593400497520750143014cb7480000018cbf34c82d80a3c027c3ee02016b303fd0ad9c9f211ca2373faa15707d20bd1a3701bc4339796baca2000000611a5a120750143014cb7280805acc0193c1a0808b45078513f81fe856ca5bef1a50fc50f51a90a03e8394fead6037886705aeb288000001810805acc0478083d1f2d25cbc166534600c9e0d1930084c44c899e8b03fd0ad88cba88029a2e18a1d01
private def o71q12x72 : List Note := unpackNotes 63 588 92 89 581 582 0x3c0069a0000001812dab171498b171829f0659694000000c034d0b9280402a11ebe8c012002752e99c04513c2b53a16f5e2000000601a0805acc17a346e037886705aeb26829138dc0ea028602996e50915c0aa4013ab5b932225f82e20402d6607fa15b2f152dc04009d4120bd1a3701bc43382d7593400497520750143014cb72849c3c81a0000006013cab4c67a24470a21e144fe07fa15b2f152dc0415707d20bd1a3701bc43382d75944000000c234b4240ea028602996e50100b5980327834e564731511b9fd50899e8b03fd0ad978a96e02121408100000030a7f56b01bc43382d759340402d66078083d05a4b9782cca68c0193c1a22dd5fea687e287a806822a5b8080c4661d7e0000006022084dd47602d248f5b803410327834049dc699a2e18a1d01
private def o71q12x73 : List Note := unpackNotes 54 588 92 25 581 581 0x1965a000d8819659e000000604a138e95058b8c14216f5e0000000c036a40cc4f80541d405080532dc805702a80091989a54289e15a699d088c000000601a3c63f1c0bd1a3601bc43302d7593000497500750142014cb7203879020024533687097e0b883c289f80ff42b4054b700055c1f402f468d806f10cc0b5d64c046968401d405080532dc8497371a800000060120521f64488e1441133d1407fa15a02a5b80048501f014fead4037886605aeb28000000308f5d5201d4050820cbe0c0b329a20064f063a82c33d08dcfea820050b5170ff42b4054b7002219875f0000003011026ea3a343c041e02037f5387166534400c9e0c3ab0b3aeb2a6991d35
private def o71q12x74 : List Note := unpackNotes 51 588 92 26 584 582 0x1dd7ad6ac5dc9e34a40a4f04320b000d341b2de48000001812da25a7ef058b8c14f867010a000000300d3440cc4f805406f10cc05aeb2609072b59a009d47584cc0a27856a715f8fb0000000601a1e31f8e01fe8568054b700048501f0132d6ca00de21980b5d64c120305788013a8a66d0e12fc17102cca68800c9e0c5e1804260044cf4500ff42b402a5b80024280f8053fab5006f10cc05aeb26090a9b9640000006013681efa20122385102cca68800c9e0c461804260000a16a00ff42b402a5b801d12140800000006040599f38081bc433171065f06009ba8e8078083c221245298c08dcfea804820193c18042410d42000000030150434248f5b0068204dd474041e020f008162274b2a6991d35
private def o71q12x75 : List Note := unpackNotes 44 588 92 26 581 582 0x8a8211217278d290292410c82c0034b00b9846000000604b68661016162e3051219c0428000000c035b059f8fe01503fd0ad00a96e002404659380275174f3e4289e15a2457e3ec0000001806d620cbe0c05994d100193c18060109801133d1403fd0ad00a96e00241e52c40027521bb0bc25f82e20832f83004dd47403c041e2f00dfd4e02cca68800c9e0c030084c000142d401fe8568054b70012215b160000000c026d13847fc24470a22c4c77088026ea3a01e020f007ce4102e16653440064f06150c02134000000605204cbc50024100c0b4a1e14b397444111ffd00f466fc36c460961d69
private def o71q12x76 : List Note := unpackNotes 39 588 92 26 581 582 0x3a8efc5b5c9e34a40a4f0491eb600d3402e6118000001812da2b0bf2858b8c14f820e156000000300d34167e3f80540193c180601098091093fe6009d4804cd30a27856a70d35048000000601a1065f06009ba8e8078083c046261f01d9bf6e003278300c02130120fcbd0c013892396ec12fc171029672e80447ff4561a0ff100af0f19004dd47403c041e023130f80a76f0700193c18060109800265e30000000c025113847fc24470a20429672e808223ffa014802bd4a0090409ba8e8083c041e018821a840000000602a0a40d6764c460961d6d
private def o71q12x77 : List Note := unpackNotes 34 588 92 26 580 582 0x451df8b6b93c694814920923d6c01a581e40560000003025b44411a80b1718289041c2ac000000601ad810d41e00a809ba8e8078083c121824de4013a8dc8d2c144f0ad121a6a090000000c036b00c0b4a029672e80447ff40341fe2015e1e32009ba8e8078083c1206c8b24013692feb9812fc1710201816940c0e8ca2809cf74036157c6d4052ce5d0088ffe854341fe2078699e69004dd47403c041e0905b480c00000060120e90ab37c24470a201a0c829a78600d0741c6f04c46095dd85
private def o71q12x78 : List Note := unpackNotes 30 588 92 26 581 581 0x128efc5b5c9e34a40a4083855001b104e60b2000000604a19b28002c5c60a069a824000000300da87d635f00a809ba8e8078083c00d916480244954fe8513c2b4d0f2c8e4000000601a147f2e2029672e80447ff40341fe200d33cd2009ba8e8078083c016d2020025a926eb9d04bf05c4024e0746514484e7ba00204204141852ce5d0088ffe808683fc4020835e6c0813751d020f010780c42c6186d6841a9da5
private def o71q12x79 : List Note := unpackNotes 27 588 92 26 580 70 0x11477e2dae4f1a520524820e15400696035b0d4000000c096d1679fb82c5c60a2434d4120000001806b609117ec02a2852ce5d050447ff4120057a94013890b8fd6144f0ad121e591c8000000c034035ad189c558ad88281d19450509cf7400a04204141429672e828223ffa0908ed050009364bdee6e12fc17100d00f22601211fb118024074651404e7ba0120d444a8024088ffe802c6186d6841a9da5
private def o71q12x80 : List Note := unpackNotes 23 588 92 26 580 582 0x75031e2ab93c6948149e0534f0c01a680d6c350000003025b474c27a0b171829f067e618000000601a682445fb00a80e8ca2809cf7401218d3d8c013294144ee144f0ad021d7ad000000180682035ad186c3ab04c801e44c0322eb97b84c6f6e08803a328a0273dd00035112a009274decfc212fc1710190407913000c80f6ec800d06418ec68d6841a9da9
private def o71q12x81 : List Note := unpackNotes 19 588 92 26 581 70 0x22818f155c9e34a40a49029a78600d2c18f6850000001812da2a8aed058b8c144833f30c000000300d6c39ad4c005450eac1320a03c89802411fb1180259203d75c289e15a1421d7ad00000018069217d5a0002412493cc07b8cae011cedf42c3ab04c8280f226009049a15400944cf3caee980319dd1
private def o71q12x82 : List Note := unpackNotes 18 588 92 26 580 69 0x25031e2ab93c6948149419f9850036205b670c000000c094a3cbca0858b8c1450875eb4000000601b1035aef8015287560990a03c89802824d0aa0049488d3fe0a27856920d6bbf000000180a824927980f7195c000c5a800eac1320079130006919f0009076b992e980319dd1
private def o71q12x83 : List Note := unpackNotes 17 588 92 25 580 70 0xebb4015ee4f1a52052780f6ec800d3416d9c30000003025951f2e28162e3052e0bb9da00000018068a0d6bbe0054512493cc147b8cae091cf55240126a7bc744289e15a035aefc000000602a08d1568486e37d401212493cc0f7195c06418fb004876b992e980319dd1
private def o71q12x84 : List Note := unpackNotes 14 588 92 25 581 70 0x45da00af7278d290292407b7640069620b6c80000001812c263736a0b171828905dced0000000c03452a2c3c802ab8fd6e2a0a11a2ad028371bea00944e59c4e144f0ad2231b14200000030250468ab400bd1a700481e723ee980319dd1
private def o71q12x85 : List Note := unpackNotes 11 64 92 25 581 69 0x3ab6cb30b93c6948a3c64b2e90334416d90000000312aa66a2442c5c60a047153da64000000c1a2545879028092663808379bc1009669f535811b19760a10a278548d01e723ee9803190de8
private def o71q12x86 : List Note := unpackNotes 10 588 92 25 580 69 0x95b65985c9e34a40a4a2a7b4d8036218d8a10000001812a5430d70162e30503843f6000000300d0177428015024998e06f37820662170e8024b33d7732fdcf3c1e05
private def o71q12x87 : List Note := unpackNotes 9 588 64 25 580 69 0x95b65984733e36500a4a1c21fa00006c45b894d010252ba090000b8bc7044924f21404084092663800379bc10001b79c6800048b03ca23fb9f3e0e05
private def o71q12x88 : List Note := unpackNotes 9 588 64 25 579 69 0x1ab6cb308e67c6ca014a43843f40000d584bee560204b166ad77817178e0811193e004084352e118001cd2b000000b0b58000487aaa803fb9f3e0e05
private def o71q12x89 : List Note := unpackNotes 8 64 64 25 580 69 0x6521a4391ccf8d941458275c66000c9097dcac0449af3540302e2f1c1010078d2f011003cd3f60004909d719800307aaa803fb9f3e00e82
private def o71q12x90 : List Note := unpackNotes 7 64 64 25 580 68 0xd48690e4733e365051413ae33000670c860c0044b58e98aa05c5e3820248c860c0044809d71980030229b243fb9f3e00e82
private def o71q12x91 : List Note := unpackNotes 5 64 64 25 580 3 0x448690e4733e3650530bd1ac4000c4402365011253c0b0da05c5e38014120eecf03fb9f3e00e88
private def o71q12x92 : List Note := unpackNotes 4 64 64 25 580 4 0x4085e2a0399f1b282808304138003088046ca022453cf9dca44ffd6e00e9c
private def o71q12x93 : List Note := unpackNotes 4 64 64 25 579 67 0x2885e2a0399f1b2828418209c00180590a70089184591644ffd6e00e9c
private def o71q12x94 : List Note := unpackNotes 4 64 64 25 579 68 0x4885e2a0399f1b2828243551400183508c98089184591644ffd6e00e9c
private def o71q12x95 : List Note := unpackNotes 4 64 64 24 579 67 0x290bc540733e36505090d545000619e6c800448b2ac6244ffd6e00e9c
private def o71q12x96 : List Note := unpackNotes 4 64 64 24 579 68 0x490bc540733e3650506b0a25000610740000448b2ac6244ffd6e00e9c
private def o71q12x97 : List Note := unpackNotes 4 64 64 24 579 68 0x490bc540733e365050390ed6000618923ec0448b2ac6244ffd6e00e9c
private def o71q12x98 : List Note := unpackNotes 4 64 64 23 579 67 0x2a178a80e67c6ca0a0e43b5800181cfb9a02245ee13444ffd6e00e9c
private def o71q12x99 : List Note := unpackNotes 3 64 349 23 580 68 0xd9f8004c7278d291a073ee6848bdc26913fd6c10e9c
private def o71q12x100 : List Note := unpackNotes 2 11 28 23 580 2 0x13e00131c9e34a01a26831b344ff5af72e
private def o71q12x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb987278d2806811fee044ff5af72e
private def o71q12x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c6619d8f9748
private def o71q12x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
private def o71q12x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c6619d8f9748
def plan71q12 : List Round := [(10,o71q12x0),(61,o71q12x1),(119,o71q12x2),(348,o71q12x3),(543,o71q12x4),(1166,o71q12x5),(2947,o71q12x6),(3848,o71q12x7),(7809,o71q12x8),(11774,o71q12x9),(14245,o71q12x10),(20332,o71q12x11),(32877,o71q12x12),(50489,o71q12x13),(57691,o71q12x14),(83963,o71q12x15),(105882,o71q12x16),(118326,o71q12x17),(162292,o71q12x18),(197743,o71q12x19),(261426,o71q12x20),(368872,o71q12x21),(433585,o71q12x22),(468962,o71q12x23),(546165,o71q12x24),(588159,o71q12x25),(679364,o71q12x26),(1083936,o71q12x27),(1227083,o71q12x28),(1467814,o71q12x29),(1555421,o71q12x30),(2053685,o71q12x31),(2166190,o71q12x32),(2531555,o71q12x33),(2941299,o71q12x34),(3240818,o71q12x35),(3732271,o71q12x36),(4277607,o71q12x37),(4472013,o71q12x38),(5545264,o71q12x39),(5781200,o71q12x40),(6275577,o71q12x41),(6534330,o71q12x42),(8258831,o71q12x43),(10304056,o71q12x44),(11063491,o71q12x45),(11458577,o71q12x46),(12280398,o71q12x47),(13595036,o71q12x48),(14055844,o71q12x49),(16538025,o71q12x50),(18176960,o71q12x51),(19934794,o71q12x52),(21817143,o71q12x53),(22473252,o71q12x54),(24530581,o71q12x55),(25978498,o71q12x56),(26726033,o71q12x57),(30708545,o71q12x58),(37011975,o71q12x59),(38978966,o71q12x60),(39991354,o71q12x61),(42075163,o71q12x62),(50015053,o71q12x63),(53741324,o71q12x64),(60409697,o71q12x65),(61814515,o71q12x66),(64697512,o71q12x67),(69209634,o71q12x68),(75588028,o71q12x69),(80653661,o71q12x70),(85969737,o71q12x71),(89656928,o71q12x72),(95408521,o71q12x73),(103502487,o71q12x74),(107737340,o71q12x75),(116595554,o71q12x76),(128423603,o71q12x77),(130893217,o71q12x78),(143779788,o71q12x79),(146467188,o71q12x80),(154755766,o71q12x81),(160473625,o71q12x82),(169345680,o71q12x83),(181741270,o71q12x84),(188188231,o71q12x85),(191475284,o71q12x86),(198178383,o71q12x87),(219346552,o71q12x88),(234371394,o71q12x89),(242166869,o71q12x90),(258339575,o71q12x91),(266723142,o71q12x92),(279679019,o71q12x93),(307000902,o71q12x94),(311742141,o71q12x95),(356925699,o71q12x96),(373025107,o71q12x97),(401060175,o71q12x98),(418622279,o71q12x99),(436754938,o71q12x100),(442928057,o71q12x101),(461840496,o71q12x102),(494699149,o71q12x103),(515237580,o71q12x104),(536408990,o71q12x105),(543609010,o71q12x106),(565644440,o71q12x107),(588343089,o71q12x108),(603850478,o71q12x109),(611718133,o71q12x110),(660550758,o71q12x111),(703429984,o71q12x112),(712250315,o71q12x113),(730139562,o71q12x114),(757602647,o71q12x115),(785833279,o71q12x116),(795416501,o71q12x117),(854769496,o71q12x118),(875272801,o71q12x119),(906716613,o71q12x120),(949950439,o71q12x121),(1006145595,o71q12x122),(1052867449,o71q12x123),(1113536148,o71q12x124),(1163928766,o71q12x125),(1202831123,o71q12x126),(1242700611,o71q12x127),(1269825410,o71q12x128),(1325404700,o71q12x129),(1368271485,o71q12x130),(1397421386,o71q12x131)]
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
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H4 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.main PrimeFourthUniversal.Cross.Split87.actual9 PrimeFourthUniversal.Cross.Split87.actual10 PrimeFourthUniversal.Cross.Split87.actual11 PrimeFourthUniversal.Cross.Split87.actual12
