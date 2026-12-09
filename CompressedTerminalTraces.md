# A compressed certificate for the last residue-87 interval

Of the 87,066,394 indices in this interval, 86,399,712 give a sum of distinct fourth powers of primes and 666,682 do not. The compressed certificate covers all thirteen progressions. Lean checked that its 26 plans decode exactly to the original plans. For each progression Lean also checked that both decoded bitsets represent the required subsets and that their union has the claimed number of set bits. [Full proof and axiom audit](FullCompressedReplay.lean) · [Thirteen independent counts](terminal87-reference.log)

Each plan has 132 rounds. Dividing each plan into blocks of up to 32 rounds gives 130 blocks. Encoding signed differences within each of five columns and using LZ4 reduces 662,411 bytes to 173,872 bytes. The Lean decoder uses natural-number arithmetic. Equality with the original plans is a kernel theorem for every plan. The independent Python replay verifies all 27,071 compressed tokens. [Decoder](PackedTraceBlocks.lean) · [Row reconstruction](PackedTraceRows.lean) · [Independent replay](verify_packed_trace_blocks.py)

The combined project-format file is 493,866 bytes. The segmented replay runs from the archive with `bash verify.sh /path/to/formal-conjectures`. Regenerating the compressed payloads with `python3 verify_packed_trace_blocks.py` uses the system LZ4 library. [Combined file](compressed-terminal/project-proof.lean) · [Four project-checked subtotals](Terminal87Subtotals.md)

The combined file reached the project checker’s 30-minute time limit. The segmented Lean replay completed all 78 axiom reports. The existing four project-format subtotals each passed the project checker.
