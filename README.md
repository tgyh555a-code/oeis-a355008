# OEIS A355008

**中文**

本项目证明 A355008 两类行按列稳定，并证明其乘积限制。原猜想的“极限集合分划正整数”一项为假，最小缺口是 **765**，且 765⋅2ʲ 对所有 j≥0 都是缺口。

- **Sigrist.lean** 是完整 Lean 4 证明。
- **A355008.pdf** 是中文证明说明，源文件为 **A355008.tex**。
- **audit.py** 独立复算前 141 行，并核对有限范围内的稳定性和乘积关系。
- **search-report.md** 记录了 2026 年 12 月 11—13 日公开记录检索及其局限。

在 Windows PowerShell 中运行 **powershell -NoProfile -ExecutionPolicy Bypass -File .\run-checks.ps1**。需安装 lean-toolchain 指定的 Lean、Python 3 和 XeLaTeX。

数值表来自 [OEIS A355008](https://oeis.org/A355008)，保留原始来源说明。此工作不主张首证，也不代表 OEIS 原作者参与或认可。

**English**

This project proves column stabilization and the stated product exclusions for OEIS A355008. The claimed partition is false. Its least missing value is **765**, and every 765⋅2ʲ, for j≥0, is also missing.

- **Sigrist.lean** contains the Lean 4 proof.
- **A355008.pdf** is the Chinese proof note, with source in **A355008.tex**.
- **audit.py** independently replays the first 141 rows and checks finite data.
- **search-report.md** documents searches for public records dated December 11–13, 2026, including limitations.

Run **powershell -NoProfile -ExecutionPolicy Bypass -File .\run-checks.ps1** in Windows PowerShell. Lean as pinned by **lean-toolchain**, Python 3, and XeLaTeX are required.

The sequence data is from [OEIS A355008](https://oeis.org/A355008). No priority claim is made, and the OEIS author is not represented as a participant or endorser.
