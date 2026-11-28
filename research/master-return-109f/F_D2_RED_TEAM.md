# RETURN109-F-D2 repair, pre-submission review (2026-11-28)
Parent F_D1_TERMINAL.md. Proof bodies only; no statement, premise, import or named target changed; no new axiom or assumption.
- MollifierLift.smoothL2_log_integrable: simp only [Pi.mul_apply, Pi.pow_apply] before the norm rewrite (reported error 93:4).
- InteriorDensity.interiorCore_dense (found by reading, not yet reported by a compiler): state c = a - t*a as an equation before linarith, since c is a local let; state the type of h1 with t rather than s N.
LogCarrierInteriorDensity has never been compiled, and the lines of smoothL2_log_integrable after the failing rewrite have not been checked by a compiler, so further errors are possible. Stage unchanged: F-D-density-assembly. Executed: test_f6r 26/26, test_transport 8/8, test_failure_visibility 2/2, real transport, real closure assembly (16 modules / 111 names). Not compiled locally. Self-review, not independent. No positivity or RH claim.
