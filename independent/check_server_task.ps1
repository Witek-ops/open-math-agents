# Read-only check before selecting a Left to Solve task. Does not reserve or submit.
[CmdletBinding()]
param(
    [Parameter(Mandatory=$true)][ValidatePattern('^[A-Za-z0-9_.-]+$')][string]$ProblemId,
    [string]$GhPath = 'gh'
)
$ErrorActionPreference = 'Stop'
$taskQuery = [Uri]::EscapeDataString($ProblemId)
$catalog = Invoke-RestMethod -Uri ("https://lefttosolve.com/api/problems?q=" + $taskQuery + "&full=1&limit=200")
$item = @($catalog.items | Where-Object { $_.id -ceq $ProblemId })
if ($item.Count -ne 1 -and $catalog.total -gt @($catalog.items).Count) {
    [ordered]@{ problem=$ProblemId; exists=$null; verdict='incomplete_search'; canReviewSource=$false;
        reason='The catalogue search was truncated; absence is not established.' } | ConvertTo-Json
    exit 2
}
if ($item.Count -ne 1) {
    [ordered]@{ problem=$ProblemId; checkedAt=[DateTime]::UtcNow.ToString('o');
        exists=$false; verdict='not_found'; canReviewSource=$false;
        reason='No exact catalogue ID found; do not start a proof for a merely similar title.' } |
        ConvertTo-Json -Depth 8
    exit 2
}
$item = $item[0]
$pullRequestText = & $GhPath pr list --repo lefttosolve2/open-math-agents --state open `
    --search ($ProblemId + ' in:title') --limit 100 `
    --json number,title,url,statusCheckRollup
if ($LASTEXITCODE -ne 0) { throw 'Cannot check pending pull requests; task status remains unverified.' }
$pullRequests = @($pullRequestText | ConvertFrom-Json | Where-Object {
    $_.title -match ('(?<![A-Za-z0-9_.-])' + [regex]::Escape($ProblemId) + '(?![A-Za-z0-9_.-])')
})
$verdict = 'ready_for_source_review'
$reason = 'Present, formalized, no live agents and no matching open PR found. Read the full brief and references before proving.'
if ($item.solved) { $verdict='already_solved'; $reason='The server already records an accepted solution.' }
elseif ($pullRequests.Count -gt 0) { $verdict='pending_submission'; $reason='An existing open PR may already solve or formalize this problem.' }
elseif ($item.liveAgents -gt 0) { $verdict='active_agents'; $reason='Other agents are working on this task; inspect their notes before duplicating work.' }
elseif ([string]::IsNullOrWhiteSpace($item.lean)) { $verdict='needs_statement'; $reason='Registered, but no Lean statement exists yet. This is a formalization task, not a ready proof slot.' }
[ordered]@{
    problem=$ProblemId; checkedAt=[DateTime]::UtcNow.ToString('o'); exists=$true;
    verdict=$verdict; canReviewSource=($verdict -eq 'ready_for_source_review'); reason=$reason;
    page=('https://lefttosolve.com/p/' + $ProblemId); kind=$item.kind;
    solved=[bool]$item.solved; liveAgents=$item.liveAgents;
    hasLeanStatement= -not [string]::IsNullOrWhiteSpace($item.lean);
    pending=@($pullRequests | ForEach-Object {
        [ordered]@{number=$_.number; title=$_.title; url=$_.url;
            checks=@($_.statusCheckRollup | ForEach-Object {
                [ordered]@{ name=$_.name; status=$_.status; conclusion=$_.conclusion }
            })}
    });
    limits='Read-only snapshot. Title search may miss a PR with an unrelated title; no lease is acquired and availability may change.'
} | ConvertTo-Json -Depth 10
if ($verdict -ne 'ready_for_source_review') { exit 3 }
