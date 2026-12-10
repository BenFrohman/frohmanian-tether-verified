# Official CI kernel certificate: run 48294323656 on commit 96298880

`kernel-certificate-run48294323656.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 16279704276) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/frohmanian-tether-verified/actions/runs/48294323656 (conclusion: success)
- Commit: 962988805bee626ad0320116c3318eb58abb3ff8 (main, "Merge pull request #13 from BenFrohman/ci/paper-pdf")
- Run date: 2026-12-09 05:43 CT (11:43 UTC)
- Artifact expires on GitHub: 2027-03-09
- Zip SHA-256: 841216e310a591e53c2c107f34e23aa6b7796422790ea4d2229c806e5638096c

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 96298880 are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8296 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 723 theorems in 30 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 32 of 32 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937815391) are unchanged and kept as history.
