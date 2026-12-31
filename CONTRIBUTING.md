# Research and submissions · 研究与投稿

[Catalogue · 研究目录](CATALOG.md) · [Version archive · 投稿版本](publications/README.md) · [Registry · 登记表](registry.json)

Research and organization can proceed independently. The repository owner decides whether to submit a manuscript or revise an existing submission. Preserve the original files, public credits, dates and evidence. Keep private correspondence and nonpublic submission details outside this repository.

**研究与整理可以自主进行。投稿和已投稿论文的修订，须由仓库所有者逐次决定。** 本仓库没有自动投稿功能。

## Work status · 工作状态

| State | 用途 | 处理方式 |
| --- | --- | --- |
| `research` | 研究中，含笔记、工具与早期稿 | 可以整理、核验和修订。记录原路径与首次提交。 |
| `follow_up` | 在先前工作上推进 | 用 `related` 指向前作，在新稿中区分已知结论、所用引理和新增结果。 |
| `ready` | 完成投稿前比对，等待本人决定 | 固定候选文件摘要。实质修改后重新核对。 |
| `locked` | 已有公开的 Hexagon 投稿记录 | 按编号逐版保存。允许其他研究引用并在新路径上延伸。 |

公开目录仅覆盖已核对的公开记录。未锁定的条目也可能有私下投递、在审或尚未公开的版本。凡已投递的稿件，收到回执即冻结相应版本。未公开时在私下保存回执、文件摘要和时间，在核清状态前暂停再次投递，不把相关信息写入公开目录。

## Citing and extending work · 引用与合并

1. 先查 [逐版归档](publications/README.md) 和相关专题。对照定理的假设、结论、证明方法与依赖。引用时写明版本号、定理编号和对应的 Git 提交。
2. 同一结论的改题、翻译、排版更新或证明整理归入原工作。若需修订已投稿件，先报请本人决定。明确获准后另存新版本，保持原编号和全部旧文件。
3. 未投稿且成果重叠的材料可以合并为一份新稿。原路径、编号、时间和贡献声明继续保留，合并稿列出来源。独立新定理可以另建 `follow_up`，写清新增内容。
4. 例如 [A362861 的早期证明](proofs/sun-a362861-1i/README.md) 与 [稀疏完备集论文](https://hexagonmath.org/abs/2612.08065v2) 共享部分结论。引用旧 Lean 证书时，只说明它核验过的部分。进一步研究稀疏性时，应与论文的新增结论逐项比对。

## Checks · 核对方法

在完整的 Git 副本中使用 Python 3.10 或更新版本。命令仅操作本地资料。

```sh
python3 -B tools/catalog.py check --history
python3 -B tools/catalog.py review primitive
python3 -B tools/test_catalog.py
```

- `check` 比较工作区与 `HEAD` 的登记表，核验文件摘要、历史版本、引用目标、重复项和目录。审查已提交的更改时用 `--base` 指定改动前可信的完整提交号。`--history` 还核对首次路径提交时间、旧分支文件、引用目录与锁定时的原件。
- `review <id>` 列出同专题材料、前后关联稿及已登记投稿。锁定稿和未就绪稿返回非零状态。候选稿需记录 `review.delta`（新结论）、`review.compared`（已核对的编号列表，至少含关联项和本专题锁定项）、`review.sha256`（候选原文摘要）与 `review.history_checked`（核对投稿史后才可设为 `true`）。
- 程序能发现相同文件、编号、规范化后相同的标题和结论摘要。换一种表述的同一数学结论需要人工判断。通过检查只说明登记与文件一致，仍需本人决定是否投递。
- 发现错误时保留原件，单列勘误建议，标明受影响的版本和定理。收到退稿、撤稿或替换通知时也保留原记录，并在再次投递前确认前一次流程已结束。

## Maintaining the catalogue · 更新目录

先提交新研究文件，再在 [登记表](registry.json) 中添加条目，使用稳定的 `id`。`path` 是主文件，`materials` 是配套资料，`scope` 概述结论，`related` 记录关联编号。跨分支引用使用完整 `pinned_commit` 与 `pinned_sha256`。首次路径时间取该路径最早新增提交的 Git committer 时间，换算为 UTC。它只证明该路径在这次提交中存在。

```sh
python3 -B tools/catalog.py build
python3 -B tools/catalog.py check --history
```

`build` 仅生成总目录、专题页和归档索引。新公开版本按 `publications/<Hexagon ID>/vN/` 追加 `paper.pdf`、`main.tex` 与 `record.json`。核对平台的文件大小和 SHA-256，保留作者、贡献声明、许可和每版时间。`record.json` 选取公开元数据，原始记录见其中的 `links.record`。锁定的早期 Git 文件列于 `protected_sha256`。

合稿新增独立路径与登记编号，再用合稿路径真实的首次提交日期登记。旧条目保留原文件、编号和日期，以 superseded_by 指向合稿，不再单独显示在当前目录。小修也在新路径追加一版，保留旧版文件、固定链接与各自时间戳；现行目录仅切换至最新获准公开的版本，工作编号和首次入库日期不变。公开日期另记。登记表须把首次版本路径与现行公开版本指向分开；在工具支持前，不通过改写原路径来切换目录。未获准公开的修订不进入本仓库。

对未锁定、未固定到其他分支的研究条目，在 `editions` 末尾追加已授权公开的版本。每版记录独立目录、`path`、`materials` 和覆盖本版所有文件的 `sha256`；目录使用最后一版。原始路径、原始配套文件和首次时间保持不动。
不要向前改写提交日期、重写旧历史或用最新稿替换历史快照。目录更新有自己的提交时间。仓库检查用于发现改动，权限控制由 GitHub 仓库设置决定。

### 既有署名补记例外

两份 Fourier v1 曾经在最初入库后、编号版本机制启用前，经作者明确允许仅补记 GPT 贡献署名。对这一既有历史采用 `founding_credit_commit` 与 `founding_credit_sha256` 固定已授权的 v1 内容，而 `first_path_commit` 及首次日期仍指向原始入库。历史核验只接受相应 TeX 在 `\maketitle` 后精确插入指定 GPT 署名一行，且补记提交必须处于原始提交与当前历史之间。不允许以此跳过实质改动的新版本规则；已提交或锁定稿仍按冻结规则处理。
