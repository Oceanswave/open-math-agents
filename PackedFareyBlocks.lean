import PackedMatrixArithmetic
namespace MinkowskiSeparation.Jump
def pack8 (k:ℕ):ℕ:=(((0x402011c13421814432c24031414c43835c52425853434441014c53c46872c37484856471c26074456c82835c73444050c14463856492c478b4c76ca20374b54888d3457cc4875c914258944774c3057cd4c868b1c35ca40764b2445092c53460813472c650b24564e4095cd1c468f4cb7d230775144a58d1435ce48b7d334889554d7522056d14cc7932c765038944b0c240b3495d02876d344c6111c565248d7552c86933cb4ce10344d34a5912475d238b4cf14440d2c944e18534b1c62070411c81872cd14639124b3501053d32ce4971c945628d3510c43932cf4da20b55d3524991474583114db1ca41724d2d00832d124e4191cb4de31345b14849d35556220d4df2d23970c535629145d1cc49f2d33da1073572503991492d418b1cd04218d14b2541092d91d02970c72da21335f14c31d1d12560852571d231f14d3622152dd0c829b1d32de10b25914e19104315010d1d70ca21b1511d80871d915221d0cb1da10f1530441110cd1560891570ce1130450d008b0d104608d047048001 >>> (12*k))%16777216)*0x200000000000000000000000000000040000000000000000000000000000008000000000000000000000000000001) &&& 0x1f8000000000000000000000000000000fc0000000000000000000000000000007e0000000000000000000000000000003f

set_option maxRecDepth 10000 in
private theorem lookup8:∀k:Fin 256,pack8 k.val=(short 8 k.val).pack:=by decide +kernel

def Encoded (n k v:ℕ):Prop:=∃w:Word,Good n k w ∧ w.pack=v

theorem encoded8 {k:ℕ} (h:k<2^8):Encoded 8 k (pack8 k):=
  ⟨short 8 k,short_good h,(lookup8 ⟨k,h⟩).symm⟩

theorem packed_double {n k:ℕ} {F:ℕ→ℕ} (size:2^n<radix)
    (sound:∀{i:ℕ},i<2^n → Encoded n i (F i)) (small:k<2^(n+n)):
    Encoded (n+n) k (packedProduct (F (k >>> n)) (F (k%2^n))):=by
  have powPos:0<2^n:=by positivity
  have left:k>>>n<2^n:=by rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul powPos,←pow_add];exact small
  obtain ⟨l,L,lp⟩:=sound left
  obtain ⟨r,R,rp⟩:=sound (Nat.mod_lt _ powPos)
  have id:(k >>> n)*2^n+k%2^n=k:=by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_add_mod' ..
  have h:=good_merge L R
  rw [id] at h
  refine ⟨l.merge r,h,?_⟩
  rw [←lp,←rp];symm
  exact packed_merge l r L.2.2.2 R.2.2.2 (L.2.1 ▸ size) (R.2.1 ▸ size)
def pack16 (k:ℕ):ℕ:=packedProduct (pack8 (k >>> 8)) (pack8 (k%256))
theorem encoded16 {k:ℕ} (small:k<2^16):Encoded 16 k (pack16 k):=
  packed_double (n:=8) (by decide +kernel) encoded8 small
def pack32 (k:ℕ):ℕ:=packedProduct (pack16 (k >>> 16)) (pack16 (k%65536))
theorem encoded32 {k:ℕ} (small:k<2^32):Encoded 32 k (pack32 k):=
  packed_double (n:=16) (by decide +kernel) encoded16 small
def pack64 (k:ℕ):ℕ:=packedProduct (pack32 (k >>> 32)) (pack32 (k%4294967296))
theorem encoded64 {k:ℕ} (small:k<2^64):Encoded 64 k (pack64 k):=
  packed_double (n:=32) (by decide +kernel) encoded32 small
def pack128 (k:ℕ):ℕ:=packedProduct (pack64 (k >>> 64)) (pack64 (k%18446744073709551616))
theorem encoded128 {k:ℕ} (small:k<2^128):Encoded 128 k (pack128 k):=
  packed_double (n:=64) (by decide +kernel) encoded64 small

def word128 (k:ℕ):Word:=unpack k (2^128) (pack128 k)
theorem word128_valid {k:ℕ} (small:k<2^128):(word128 k).Valid:=by
  obtain ⟨w,⟨v,m,j,r⟩,eq⟩:=encoded128 small
  unfold word128
  rw [←eq,←m,←j,unpack_pack w r (m ▸ (by decide +kernel : 2^128<radix))]
  exact v
#print axioms word128_valid
end MinkowskiSeparation.Jump
