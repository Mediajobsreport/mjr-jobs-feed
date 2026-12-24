# MJR Google Jobs Indexing — isolated pilot

Dry-run-only Cloudflare Worker for the public JBoard job sitemap. Does not write to JBoard, IndexNow, the main website, or Google. No public write endpoint. Only individual URLs on the jobs.mediajobsreport.com host are eligible.

## Run tests
`node --test worker.test.mjs google-client.test.mjs`

## Cloudflare setup (isolated)
Create a new Worker named mjr-google-jobs-indexing, and its own KV namespace MJR_GOOGLE_JOBS_PILOT_STATE. Bind as STATE. Upload worker.mjs as an ES module. No production routes. Keep PAUSED=true until the initial runtime test. LIVE=false (the source also hard-locks live mode). BACKLOG_URLS is an optional whitespace-separated list of individual URLs selected from Search Console; only URLs present in the current sitemap are accepted. Do not commit this list or credentials. The first run records a baseline; no bulk submissions are planned. Confirm a spare cron slot and CPU usage before enabling a 30-minute trigger. No paid plan upgrades. If limits are exceeded, keep disabled and use an isolated scheduler instead.

The pilot is intentionally not a production indexing sender. It enforces a simulated quota of 150/day (Pacific date), validates at most 8 candidate pages per run, retains 500 recent observations, refuses incomplete/failed sitemap fetches and large (>20%) drops, waits for two complete scans and at least 20 minutes before considering a removed URL, and requires an actual 404/410 for removal. Update eligibility checks HTTP status, canonical, robots meta/header, basic JobPosting JSON-LD fields and expiry/remote geography. This is preliminary validation, not a complete rich-results test. Google's actual index status requires Search Console; schema validity does not guarantee indexing. Lastmod is only a change signal, not a content fingerprint; same-day edits may need a separate trusted signal. A sitemap absence alone is not a deletion.

## Authentication and transactional quota prototype

The standalone google-client.mjs signs a service-account OAuth JWT, caches short-lived tokens, supports a read-only notification metadata check, and has a mock-only publish method. Tests use a generated throwaway RSA key and fake HTTP responses. No real credential has been configured. The separate ledger.sql and ledger.mjs implement atomic D1-compatible quota reservation, event deduplication and terminal attempt status; tests run against local SQLite rather than Cloudflare D1. The Worker is not wired to either module and cannot publish.

## Production activation gate (not authorized in this pilot)
1. Confirm Google Cloud project, Indexing API quota and dedicated service account delegated ownership on jobs subdomain only. Store credentials solely as encrypted secrets; no keys in GitHub or logs.
2. Connect the tested standalone authentication client and transactional D1 ledger to a reviewed live sender; define safe claim/retry, stale-job revalidation and ambiguous response reconciliation. API must accept only validated job URLs. Verify robots.txt and Google job posting guidelines and actual index status. Test authentication/metadata before a separately approved live trial.
3. Confirm free plan account usage and cron slots, measure actual Worker CPU and subrequests against the live sitemap, and approve a limited send batch.
4. Audit failed submissions, expired jobs, quota and indexing trends before expanding. Rollback: pause/disable only this isolated worker; leave other services untouched.
