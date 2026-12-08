#!/usr/bin/env python3
"""Publish or update a preprint release on Zenodo via the official REST API.

Uploads the compiled preprint PDF first so Zenodo renders it as the primary
inline-previewed document on the record landing page, followed by the LaTeX
source zip and optional companion Lean 4 archive.

Environment variables:
  ZENODO_TOKEN       (required) Zenodo Personal Access Token with scopes
                     `deposit:write` and `deposit:actions`.
  ZENODO_RECORD_ID   (optional) Existing Zenodo record/concept ID to create a
                     new version under the same Concept DOI. If unset or empty,
                     creates a brand-new Zenodo record.
  ZENODO_SANDBOX     (optional) "true" to target https://sandbox.zenodo.org/api;
                     defaults to "false" (production https://zenodo.org/api).
  ZENODO_PUBLISH     (optional) "true" (default) to publish and mint the DOI
                     immediately; "false" to stop at an uploaded Zenodo draft.
  RELEASE_VERSION    (optional) Version string (e.g. "v1.0.0") recorded in
                     Zenodo metadata.
"""

from __future__ import annotations

import datetime as dt
import json
import os
import pathlib
import sys
import urllib.error
import urllib.parse
import urllib.request


def api_request(
    method: str,
    url: str,
    token: str,
    *,
    json_body: dict | None = None,
    raw_path: pathlib.Path | None = None,
) -> tuple[int, dict]:
    headers = {"Authorization": f"Bearer {token}", "Accept": "application/json"}
    data = None
    if json_body is not None:
        data = json.dumps(json_body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    elif raw_path is not None:
        data = raw_path.read_bytes()
        headers["Content-Type"] = "application/octet-stream"

    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=300) as resp:
            body = resp.read().decode("utf-8")
            return resp.status, (json.loads(body) if body else {})
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(
            f"Zenodo API {method} {url} failed with HTTP {exc.code}: {err_body}"
        ) from exc


def main() -> int:
    if len(sys.argv) < 2:
        print(
            "Usage: zenodo_publish.py <primary_pdf> [extra_file_1 ...]",
            file=sys.stderr,
        )
        return 2

    files_to_upload = [pathlib.Path(p).resolve() for p in sys.argv[1:]]
    for path in files_to_upload:
        if not path.is_file():
            raise FileNotFoundError(f"Upload artifact not found: {path}")

    token = os.environ.get("ZENODO_TOKEN", "").strip()
    if not token:
        raise RuntimeError(
            "ZENODO_TOKEN is empty. Add a Zenodo Personal Access Token "
            "(scopes: deposit:write, deposit:actions) to GitHub Secrets."
        )

    use_sandbox = os.environ.get("ZENODO_SANDBOX", "false").strip().lower() == "true"
    auto_publish = os.environ.get("ZENODO_PUBLISH", "true").strip().lower() != "false"
    record_id = os.environ.get("ZENODO_RECORD_ID", "").strip()
    version = os.environ.get("RELEASE_VERSION", "").strip()

    base_url = (
        "https://sandbox.zenodo.org/api"
        if use_sandbox
        else "https://zenodo.org/api"
    )
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    zenodo_json_path = repo_root / ".zenodo.json"
    metadata = json.loads(zenodo_json_path.read_text(encoding="utf-8"))
    metadata["publication_date"] = dt.date.today().isoformat()
    if version:
        metadata["version"] = version

    if record_id:
        print(f"Creating new Zenodo draft version from record {record_id}...")
        _, ver_resp = api_request(
            "POST",
            f"{base_url}/deposit/depositions/{record_id}/actions/newversion",
            token,
        )
        latest_draft_url = ver_resp.get("links", {}).get("latest_draft")
        if not latest_draft_url:
            raise RuntimeError(
                f"Missing links.latest_draft in newversion response: {ver_resp}"
            )
        _, draft = api_request("GET", latest_draft_url, token)
        for existing in draft.get("files", []):
            self_link = existing.get("links", {}).get("self")
            if self_link:
                api_request("DELETE", self_link, token)
        _, draft = api_request("GET", latest_draft_url, token)
    else:
        print(f"Creating new Zenodo deposition on {base_url}...")
        _, draft = api_request(
            "POST", f"{base_url}/deposit/depositions", token, json_body={}
        )

    dep_id = draft["id"]
    bucket_url = draft["links"]["bucket"]
    print(f"Draft deposition ID: {dep_id}")

    for path in files_to_upload:
        encoded_name = urllib.parse.quote(path.name)
        print(f"Uploading {path.name} ({path.stat().st_size} bytes) to bucket...")
        api_request("PUT", f"{bucket_url}/{encoded_name}", token, raw_path=path)

    print("Updating Zenodo deposition metadata from .zenodo.json...")
    api_request(
        "PUT",
        f"{base_url}/deposit/depositions/{dep_id}",
        token,
        json_body={"metadata": metadata},
    )

    if auto_publish:
        print(f"Publishing Zenodo deposition {dep_id}...")
        _, pub = api_request(
            "POST",
            f"{base_url}/deposit/depositions/{dep_id}/actions/publish",
            token,
        )
        doi = pub.get("doi", "")
        conceptdoi = pub.get("conceptdoi", "")
        html_url = pub.get("links", {}).get("record_html") or pub.get(
            "links", {}
        ).get("html", "")
        status_label = "Published"
    else:
        _, pub = api_request(
            "GET", f"{base_url}/deposit/depositions/{dep_id}", token
        )
        doi = pub.get("metadata", {}).get("prereserve_doi", {}).get("doi", "")
        conceptdoi = pub.get("conceptdoi", "")
        html_url = pub.get("links", {}).get("html", "")
        status_label = "Draft saved (ready for manual review & publish)"

    summary = (
        f"### Zenodo Preprint Release ({status_label})\n"
        f"- **Deposition / Record ID**: `{dep_id}`\n"
        f"- **Version DOI**: `{doi}`\n"
        f"- **Concept DOI**: `{conceptdoi}`\n"
        f"- **Zenodo URL**: {html_url}\n"
    )
    print(summary)

    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a", encoding="utf-8") as fh:
            fh.write(summary + "\n")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
