# DR006-A2.2 — off-bank inverse-weight pilot (2026-12-02 PST)

Classification: **OPEN / native verification running**. The claim scope is two inverse weights, one per sector. This is a preparatory slice of DR006-A2.2, not the full weighted tail coefficient pilot or CR-ALP admission.

- Source commit: `ee7aba9c6d911a460f6b734a268554d406a9fbc6`; generator blob: `ea8b34b94cd40fd434cdd6d8117699e59e01a170`.
- Native run: https://github.com/monocap-tech/canonical-return/actions/runs/47039701486 (push, in progress at initial readback); job `144024639669`, step `Verify DR006-A2.2 off-bank inverse weights` pending at initial readback.
- Input pins: sector 1 `c92babc07824d677dcf24a4f197a47b73c19ea6b4d07f80ad95a6f7e9b558a48`; sector 2 `ab36ab03de908f4b873107bc600fc39d0484aab866842bba7fffef1cbd4e5d92`.
- Trial-source SHA-256 pins: sector 1 `c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c`; sector 2 `cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172`.
- The generator checks that 851 and 852 lie outside the low and bank sets. It derives the two inverse weights from `Freq.dcapQ`, `Rows.iwOk`, `Rows.iwBox` and `Rows.wt_enc`. The native workflow compiles the emitted theorems and audits their axioms. No generated Lean source is committed.
- The A2.1 generator and its frozen input hashes remain unchanged.

**Remaining work:** authenticate the run and retain its exact receipts after completion; construct original `rxl` and pole entry enclosures, `cmRow_sound` correction columns, `zRow_sound` for 43 plus 42 response entries and `eVal_sound` for two trial residuals; cover bank-tail overlaps (first tail frequencies 87 and 86), then accumulate the complete tail list. There is no completed coefficient verification or admission claim here.
